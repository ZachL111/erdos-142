#!/usr/bin/env python3
"""Exact checks for Interpolation in the two-regime torus tower.

Use Python 3.11 or later. The default rebuilds the original profile with
the pinned sibling verifier. A saved exact profile can replace that step.
No third-party modules or network access are needed.
"""
import argparse
import hashlib
import importlib.util
import json
import tempfile
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE_ID = '84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b'
PROFILE_ID = '911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b'
LAM = Q('0.580518527690')
MU = Q('0.580518528100')
GAP = Q(27, 10**12)
C, D, E = Q('.386'), Q('.0656'), Q('.000003')
N0, RATE, COUNT, SCALE = 98304, 1536, 2048, 10**24
L, R = Q(-1, 2), Q(5, 6)
B = Q(N0, 82808)
r = Q(36217, N0)
g = B - 1/(2*r)
xp = Q(40464, N0)
z1 = B*xp
K = Q('.00743')


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def base_module(source):
    require(digest(source.read_bytes()) == SOURCE_ID, 'unexpected tower source')
    spec = importlib.util.spec_from_file_location('two_regime', source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_profile(blob):
    require(digest(blob) == PROFILE_ID, 'unexpected tower profile')
    return json.loads(blob)


def pos(x):
    return max(Q(0), x)


def floor(x):
    return x // 1


def ceil(x):
    return -floor(-x)


def coefficient_checks(A, data):
    require(A.lam == Q(data['lam']) == LAM and A.aux-LAM == Q(82, 10**12),
            'base and auxiliary rates')
    require((A.n, A.B, A.r, A.g, A.kappa) == (N0, B, r, g, K), 'base parameters')
    require(A.T == 888*B/N0 and A.j_pre_start == 40464, 'marked region')
    W = data['w_ord']
    u, v = A.build_cell_endpoints(W, data['pre_knots_0'], data['h_knots_0'])
    require(all(x <= y for x, y in zip(u, v)), 'negative cell slope')
    jump = max(abs(Q(x-y, A.unit)) for x, y in zip(u[1:], v))
    require(jump < Q(347, 10**10) and B*jump/2 < Q(25, 10**9), 'profile jumps')
    require(Q(7, 2)-3*B**2*Q('1.08')/2 < Q(5, 4), 'signed curvature')
    # The remaining jump and the knot ratios are bounds from the pinned
    # two-regime verification. Recheck the numerical implications.
    require(Q('.0000000249') < Q(25, 10**9), 'reflected jump')
    require(Q(236, 10**12)*LAM*Q(4, 5) > GAP, 'pre-marked slack')
    require(Q(48, 10**12)*LAM*(1-A.T/64) > GAP, 'marked slack')
    qc = A.cubic_Q_constants()
    require(qc['Q_min_A'] > Q('.449') and qc['m3_max_A'] < Q('.11')
            and qc['m4_abs_max_A'] < Q('.15') and abs(qc['m5']) < Q('.01'),
            'signed child bounds')
    require(Q('.449')-Q('.11')*K/2-Q('.15')*K**2/4-Q('.01')*K**3/8 > 2*LAM*C,
            'positive memory gain')
    require(-A.eta1+2*A.eta2/3 > 4*LAM*D, 'proxy derivative gain')
    require(A.eps_pos*(1+K/(4*LAM)) < A.eps_neg-E, 'negative memory gain')
    require(max(qc['m3_max_full'], qc['m4_abs_max_full'], abs(qc['m5'])) < 1
            and qc['Q_max_full'] < 1 and qc['Q_min_full'] > 0, 'profile bounds')
    require(K/2+K**3+K**4+K**5+C*K**3/4+D*K**3/2+E*K**2/2 < Q('.004'),
            'ordinary upper bound')
    require(Q('.24')*(37*B/N0)**2/(4*LAM) < Q('.001')
            and Q('.6')*(10*B/N0)**2/(4*LAM) < Q('.001'), 'selector upper bound')
    require(Q('1.004')*3/(4*LAM) < Q('1.36'), 'second-stage upper bound')
    # Check all vertices of the parameter ranges and both pre-marked classes.
    vertices = [A.mark_params_at(t, c)
                for t in (Q(0), A.t_mid, A.T) for c in (0, 1)]
    for row in A.tier_derived(A.PRE_TIERS_DEFAULT):
        vertices.extend((row[5:10], row[10:15]))
    for delta, ce, alpha, _, b in vertices:
        require(Q('1.13') <= b <= B < Q('1.2') and 0 <= delta <= Q('.002'),
                'selector enclosure')
        require(4*abs(ce)+R*abs(alpha) <= Q('.014'), 'memory enclosure')
    # On the pre-marked moving boundaries, |u| <= 1/2, |S| <= 1/2.
    # Use the positive upper and lower direct endpoint contributions.
    penalty = K/4+(K/2)**2+(K/2)**3+(K/2)**5+A.eps_pos*K**2/4
    require(all(min(t[9], t[14]) >= B-Q('.012') for t in A.tier_derived(A.PRE_TIERS_DEFAULT)),
            'pre-marked selector slopes')
    lower = ((B-Q('.012'))*(Q('.8')-penalty)
             + (-g-Q('.010'))*(Q('.15')-penalty))
    require(all(0 <= v[2] <= Q('.010') for v in vertices), 'slope enclosure')
    require(lower > Q('.96') and lower*Q(3, 2)/(2*LAM) > Q('1.2'),
            'pre-marked curvature')
    print('Base profile, endpoint gains, signed curvature and parameter bounds passed.')


def marked_checks(A, data):
    """Direct evaluation on every strict eighth-division point.

    Use the published primitive integrals without the compiled row plans.
    The original profile and all its interpolation intervals stay fixed.
    """
    P0, P1, H0, H1 = [data[key] for key in
                      ('pre_knots_0', 'pre_knots_1', 'h_knots_0', 'h_knots_1')]
    u, v = A.build_cell_endpoints(data['w_ord'], P0, H0)
    at = A.primitives_cells(u, v)[-1]
    area = sum(p[0]+2*p[1]+p[2] for p in P1)*10*B/(2*N0*A.unit)
    area += sum(x+y for x, y in zip(H1, H1[1:]))*A.T/(48*A.unit)
    qc = A.cubic_Q_constants()

    def branch(b, delta, ce, alpha, sign):
        ga = g+alpha
        right = (z1+2*sign*delta)/b
        knots = [(r-A.hi+2*sign*delta)/b,
                 (r-A.hi+2*sign*delta)/(b+K/A.beta),
                 Q(0), 2*sign*(delta+ce)/(b-ga),
                 (A.hi-r+4*sign*delta)/(2*(b+K/A.beta)),
                 (A.hi-r+4*sign*delta)/(2*b),
                 (A.hi+4*sign*delta)/(2*b),
                 (Q(1, 2)+2*sign*(delta+ce))/(b-ga)]
        points = sorted({A.lo, right} | {p for p in knots if A.lo < p < right})
        value = A.hi+(area-Q(1, 2)-2*sign*delta-A.T)/b
        for x, y in zip(points, points[1:]):
            sub = A.precompute_subinterval(
                x, y, b, delta, ce, alpha, sign, LAM, qc, A.eps_pos, A.eps_neg,
                A.c_chi0_p, A.c_chi1_p, A.c_chi0_m, A.c_chi1_m,
                compile_lin=False)
            value += A.eval_subinterval_uncached(sub, at, LAM)/LAM
        return value

    ratios = [[], []]
    step = A.T/24
    for i in range(24):
        phase = int(i >= 7)
        for j in range(1, 8):
            t = (i+Q(j, 8))*step
            # The two classes coincide from knot seven onwards.
            for cl in range(1 if phase else 2):
                delta, ce, alpha, _, b = A.mark_params_at(t, cl)
                value = (branch(b, delta, ce, alpha, 1)/2
                         + branch(b, delta, ce, alpha, -2)/4)
                knots = H1 if cl else H0
                height = Q((8-j)*knots[i]+j*knots[i+1], 8*A.unit)
                excess = b*(value-LAM*height-GAP)
                ratios[phase].append(excess/(Q(6, 5)*step**2*j*(8-j)/64))
    require([len(v) for v in ratios] == [98, 119], 'marked sample count')
    require(min(ratios[0]) >= Q('.24') and min(ratios[1]) >= Q('.19'),
            'marked interpolation coefficients')
    print('Marked samples passed (98 + 119). Minima rounded down in units of 1e-5:',
          *(floor(10**5*min(v)) for v in ratios))
    return ratios


def selector_integral(a, b):
    """Lower integral of lambda times the selector bonus on [a,b].

    Count complete intervals only. The factor 63/64 is the trapezoidal
    adjustment for linear interpolation at the eighth-division points.
    """
    total = Q(0)
    left = xp
    for length, count, c in ((10, 94, Q('.6')),
                             (37, 7, Q('.24')*Q(63, 64)),
                             (37, 17, Q('.19')*Q(63, 64))):
        step = Q(length, N0)
        start = max(0, ceil((a-left)/step))
        end = min(count, floor((b-left)/step))
        total += max(0, end-start)*c*B**2*step**3/6
        left += count*step
    return total


def bonus(a, b, x, y, m):
    """Income from ordinary children in [a,b] with memory m*kappa*s."""
    if b <= a:
        return Q(0)
    total = selector_integral(a, b)/LAM
    b = min(b, r)
    if b <= a:
        return total
    lo, hi = sorted((m*x, m*y))
    sq = pos(lo)**2+pos(-hi)**2
    total += K**3*(C*pos(lo)*(b**3-a**3)/3
                   + D*sq*(pos(b)**2-pos(a)**2)/2)
    total += E*K**2*pos(-hi)*(pos(-a)**2-pos(-b)**2)/2
    return total


@dataclass(frozen=True)
class Row:
    child: int
    gain: Q
    upper: Q
    direct: tuple
    reflected: tuple


def lower_rows(data):
    W = data['w_ord']
    unit = data['unit']
    step = N0 // RATE
    require(N0 == step*RATE and (R-L)*RATE == COUNT, 'bin alignment')
    for ordinary in (True, False):
        for i in range(COUNT):
            x = L+Q(i, RATE)
            y = x+Q(1, RATE)
            if ordinary:
                low, high, width = B*x, B*y, K
            else:
                low = min(B*x, Q('1.13')*x)-Q('.004')
                high = max(B*y, Q('1.13')*y)+Q('.008')
                width = Q('.014')
            a = max(g*x+width, min(high, Q(1, 2))-Q(1, 2))-Q(1, 3)
            a0 = max(g*y-width, min(low, Q(1, 2))-Q(1, 2))-Q(1, 3)
            b = min(a0+1, min(low, Q(1, 2))+Q(2, 3))
            c = Q(2, 3)-2*min(low, Q(1, 2))
            d = -2*a
            direct = (max(L, a), min(R, b))
            reflected = (max(L, c), min(R, d))
            upper = Q('1.004') if ordinary else Q('1.36')
            if high < z1:
                child = 0
                gain = (bonus(*direct, x, y, -1)/2
                        + bonus(*reflected, x, y, 2)/4)
                if ordinary:
                    nodes = W[i*step:(i+1)*step+1]
                    require(len(nodes) == step+1, 'incomplete ordinary interval')
                    upper = Q(max(nodes), unit)+Q('.004')
                    bound = Q('.995') if y <= 0 else Q(5, 4)
                    gain += pos(Q(82, 10**12)*Q(min(nodes), unit)
                                - bound/(8*N0**2)-Q(25, 4*N0*10**9))
                else:
                    mass = (1+max((B-g)*y, (Q('1.13')-g)*y)+Q('.022'))/2
                    upper = min(upper, Q('1.004')*mass/LAM)
            elif low >= z1:
                child, gain, upper = 1, GAP, Q('1.001')
            else:
                child, gain = 2, Q(0)
            yield Row(child, gain, upper, direct, reflected)


def integrator(heights):
    """Exact step integral from a prefix table, in height units."""
    sums = list(accumulate(heights, initial=0))

    def area(x):
        t = RATE*(x-L)
        i = min(COUNT-1, floor(t))
        return (sums[i]+(t-i)*heights[i])/RATE

    def interval(a, b):
        return area(b)-area(a) if a < b else Q(0)

    return interval


def check_vector(rows, heights, mu=MU, include_income=True):
    require(len(heights) == len(rows) == 2*COUNT, 'height count')
    require(all(type(v) is int and 0 <= v <= SCALE//100 for v in heights),
            'invalid height')
    ordin, other = heights[:COUNT], heights[COUNT:]
    integrals = [integrator(v) for v in (ordin, other, list(map(min, ordin, other)))]
    gaps = []
    for i, row in enumerate(rows):
        integral = integrals[row.child]
        incoming = integral(*row.direct)/2+integral(*row.reflected)/4
        slack = (row.gain if include_income else 0) + incoming/SCALE
        slack -= (mu-LAM)*row.upper+mu*Q(heights[i], SCALE)
        require(slack > 0, f'nonpositive residual in bin {i}')
        gaps.append(slack)
    return gaps


def rebuild(rows):
    """Reproduce the supplied heights. This search does not prove the result.

    Downward rounding keeps the calculation small. check_vector evaluates
    the inequalities from scratch with no rounding at the integrals.
    """
    def location(x):
        t = (min(R, max(L, x))-L)*RATE
        i = min(COUNT-1, floor(t))
        return i, (t-i).numerator, (t-i).denominator

    def pair(ab):
        x, y = ab
        return (location(x), location(max(x, y)))

    work = [(v.child, floor(SCALE*v.gain), ceil(SCALE*v.upper),
             *pair(v.direct), *pair(v.reflected)) for v in rows]
    heights = [0]*len(rows)
    for _ in range(24):
        a0, a1 = heights[:COUNT], heights[COUNT:]
        values = [a0, a1, list(map(min, a0, a1))]
        prefixes = [list(accumulate(a, initial=0)) for a in values]
        inputs = []
        for child, gain, _, a, b, c, d in work:
            def approx(point):
                index, numerator, denominator = point
                return (prefixes[child][index]
                        + values[child][index]*numerator//denominator)

            payment = (2*(approx(b)-approx(a))+approx(d)-approx(c)-3)//(4*RATE)
            inputs.append(gain+payment)
        scale = 10**18
        e = min(p*scale//w[2] for p, w in zip(inputs, work))
        heights = [(p*scale-e*w[2])//(floor(LAM*scale)+e)
                   for p, w in zip(inputs, work)]
    return heights


def log_interval(x):
    require(x > 1 and isinstance(x, Q), 'logarithm argument')
    y = (x-1)/(x+1)
    lo = 2*sum(y**(2*j+1)/(2*j+1) for j in range(24))
    return lo, lo+2*y**49/(49*(1-y*y))


def conversions():
    lo, hi = log_interval(1/MU)
    low2, high2 = log_interval(Q(2))
    require(LAM < Q('.580518527940') < Q('.580518528000') < MU, 'rate order')
    for tag, left, right, lower in (
            ('binary', 8*lo/high2, 8*hi/low2, 2505331884336506),
            ('natural', 8*lo, 8*hi, 2085825612784762)):
        require(Q(lower, 10**15)**2 < left < right < Q(lower+1, 10**15)**2,
                tag+' conversion')
        print(tag, 'coefficient lies strictly between', lower,
              'and', lower+1, 'in units of 1e-15.')


def scheduling():
    trace = Q(5, 24)+Q(1, 2)
    det = Q(5, 48)-Q(203, 2400)
    a = Q(3, 4)
    b = Q(41, 75)/4+a/2
    c = trace*b-det*a
    require((trace, det, b, c) ==
            (Q(17, 24), Q(47, 2400), Q(307, 600), Q(2003, 5760)),
            'matrix recurrence')
    require(trace**2-4*det == Q(152425, 600**2) and 152425 < 391**2,
            'spectral comparison')
    require(a > b/a == Q(307, 450) > Q(17, 25) and c/b < b/a, 'initial ratios')
    require(b*c*c < a**3*(b/a)**5 < Q(1, 16), 'three free levels in eight')
    # On (1/3,1/2), log R(t)=(3t-1) log b+(1-2t) log c.
    bl, bu = log_interval(1/b)
    cl, cu = log_interval(1/c)
    left, right = Q('.38730738918'), Q('.38730738919')
    require((3*left-1)*bl+(1-2*left)*cl > log_interval(Q(2))[1]/2, 'threshold lower')
    require((3*right-1)*bu+(1-2*right)*cu < log_interval(Q(2))[0]/2,
            'threshold upper')
    print('Capped matrix, gap ratios and 0.38730738918 < threshold < 0.38730738919 passed.')


def negative_controls(blob, rows, heights, ratios):
    def reject(name, action):
        try:
            action()
        except ValueError:
            print('Rejected:', name)
            return
        raise ValueError('negative control accepted: '+name)

    reject('altered base profile', lambda: read_profile(blob+b' '))
    reject('missing height', lambda: check_vector(rows, heights[:-1]))
    reject('increased first height',
           lambda: check_vector(rows, [heights[0]+SCALE//1000]+heights[1:]))
    reject('erased income', lambda: check_vector(rows, heights, include_income=False))
    reject('rate increased by 1e-11', lambda: check_vector(rows, heights, MU+Q(1, 10**11)))
    reject('marked coefficient raised to 1/4',
           lambda: require(min(ratios[0]) >= Q(1, 4), 'first phase'))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source', type=Path, default=HERE.parent/'two-regime-tower'/'verify.py',
                   help='location of the pinned two-regime verifier')
    p.add_argument('--profile', type=Path, help='previous --dump-witness output from that verifier')
    p.add_argument('--rebuild', action='store_true', help='also reproduce the height search')
    p.add_argument('--controls', action='store_true', help='also perform six rejection tests')
    args = p.parse_args()
    A = base_module(args.source)
    if args.profile:
        blob = args.profile.read_bytes()
    else:
        with tempfile.TemporaryDirectory() as name:
            path = Path(name)/'profile.json'
            A.build_and_verify(dump_witness_path=str(path), verbose=False)
            blob = path.read_bytes()
    data = read_profile(blob)
    print('Two-regime verifier SHA-256:', SOURCE_ID)
    print('Fixed profile SHA-256:', PROFILE_ID)
    coefficient_checks(A, data)
    ratios = marked_checks(A, data)
    rows = list(lower_rows(data))
    heights = json.loads((HERE/'heights.json').read_bytes())
    gaps = check_vector(rows, heights)
    require(min(gaps) > Q(228561, 10**18), 'stated minimum bound')
    require(all(isinstance(x, Q) for x in gaps), 'inexact arithmetic')
    print('Residuals passed:', len(gaps), 'bins. Minimum rounded down in units of 1e-18:',
          floor(10**18*min(gaps)), 'at zero-based bin', gaps.index(min(gaps)))
    if args.rebuild:
        require(heights == rebuild(rows), 'height reconstruction')
        print('Reproduced every height after 24 iterations.')
    conversions()
    scheduling()
    if args.controls:
        negative_controls(blob, rows, heights, ratios)
    print('All checks passed at rate 0.580518528100.')


if __name__ == '__main__':
    main()
