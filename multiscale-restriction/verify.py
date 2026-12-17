"""Exact multiscale restriction certificate. Standard library, Python 3.9+.

Input probabilities have denominator 10^10. All inequalities are tested
with rational arithmetic, independently of the numerical search.
"""
import csv
from dataclasses import dataclass, replace
from fractions import Fraction as F
from pathlib import Path

A = F('1.7227')
EPS = F('0.000001')
MARGIN = F('0.00001')
NU = 1 - A/2 + EPS/2
T = 1 + NU + EPS/2
C = 3 - T + EPS
SIGMA = (C-1)/C + EPS
CAP = NU + EPS
MU = (2-C)/(3-C)
TARGET = 2*T/(3-C)
B0 = (C*A-T)/(C-1) - EPS
B1 = 3*A/2
B2 = (A+CAP-SIGMA*B0)/(F(2, 3)-SIGMA)
EJ = F('0.30')
X1 = 1-NU-EPS
X2 = T/2+NU
L2 = 1-EPS
DEN = 10**10


class Rejected(ValueError):
    pass


def require(ok, msg):
    if not ok:
        raise Rejected(msg)


def lower(v, places=12):
    a = (v.numerator*10**places)//v.denominator
    sign = '-' if a < 0 else ''
    u, r = divmod(abs(a), 10**places)
    return f'{sign}{u}.{r:0{places}d}'


@dataclass(frozen=True)
class Scale:
    s: F
    pivot: int
    single: int
    blend: int


def read():
    with Path(__file__).with_name('witness.csv').open(newline='') as stream:
        rows = csv.reader(stream)
        require(next(rows) == ['s', 'pivot', 'single', 'blend'], 'header')
        return [Scale(F(s), int(b), int(n), int(m)) for s, b, n, m in rows]


def ambient(rows):
    require(len(rows) == 100, 'scale count')
    require(all(0 < row.s < 1 and row.pivot in (0, 1)
                and min(row.single, row.blend) >= 0 for row in rows), 'row')
    require(sum(row.single+row.blend for row in rows) == DEN, 'normalization')
    require(all(x.s < y.s for x, y in zip(rows, rows[1:])), 'order')
    lo, hi = rows[0].s, rows[-1].s
    require(1 < T < A < 2 and 3-T < C <= 2, 'range')
    require(2 < B0 < (C*A-T)/(C-1) and B0 < B1 < B2, 'breakpoints')
    require(0 < NU < CAP < (B0-T)/C and (C-1)/C < SIGMA < F(2, 3), 'classes')
    require(F(2, 3)*B2-A == CAP+SIGMA*(B2-B0), 'coverage intersection')
    require(NU < lo-hi/2 and hi+NU < 1, 'thinning')
    require((A+hi)/2+NU < A, 'small subsets')
    require(2*NU < EJ < B0-T and T+2*EJ+NU < A+lo, 'projection')
    require(hi < min(X1, X2) and max(X1, X2)+NU < 1, 'chord arities')
    require(0 < L2 < min(1, B0/T), 'replica range')
    require(2*X2-L2*T-max(2, C*L2)*NU > 0, 'shuffle')
    require(A+lo-hi/2 > 0, 'payoff')


@dataclass(frozen=True)
class Experiment:
    i: int
    s: F
    p: F
    pivot: F
    k: F
    lam: F
    gam: F
    slope: F
    alpha: F


def experiments(rows):
    for i, row in enumerate(rows, 1):
        s = row.s
        b = (B0, B1)[row.pivot]
        l, l1 = 2*s/b, 2*X1/b
        require(0 < l <= 1 and 0 < l1 <= 1, 'single or chord weight')
        a, a2 = s/X1, s/X2
        z = a2*L2
        for mixed, n in enumerate((row.single, row.blend)):
            if n == 0:
                continue
            if mixed:
                w2 = (l-F(1, 3))/(l+(2*C/3-1)*z)
                w1 = ((1-C*z*w2)/3 - (1-a2)*w2)/(1-a)
                w0 = 1-w1-w2
                require(min(w0, w1, w2) > 0, 'positive mixture')
            else:
                w0, w1, w2 = F(1), F(0), F(0)
            k = w0+w1*a+w2*a2
            lam = 2*(1-k)+w0*l+w1*a*l1+w2*z
            gam = 3*(1-k)+w2*C*z
            slope = w0*l+w1*a*l1
            alpha = lam+k-1-2*MU
            require(slope == (1-w2)*l and a*l1 == l, 'common pivot')
            require((lam, gam) == ((1, 1) if mixed else (l, 0)), 'identities')
            require(0 <= gam <= lam <= 1 and 1-lam+gam > 0, 'information')
            require(0 < k <= 1 and alpha > 0, 'coverage')
            require(1-k*SIGMA-slope > 0, 'tail slope')
            yield Experiment(i, s, F(n, DEN), b, k, lam, gam, slope, alpha)


def vertices():
    # The coverage line meets the bottom at B1 and the cap at B2.
    for b in (B0, B1, B2):
        for g in (F(0), CAP+SIGMA*(b-B0)):
            yield b, g


def base(e, u, b, g):
    D = max(0, 3*A+3*g-2*b)
    if e.i < u:
        return (e.lam-2*MU)*D
    return b-e.s-e.k*g-e.slope*max(0, b-e.pivot)+e.alpha*D


def sweep(initial, slope, changes):
    """Continuous piecewise affine minimum from its derivative jumps."""
    best = value = initial
    x = F(0)
    for t, jump in sorted(changes):
        require(t >= x, 'knot order')
        value += slope*(t-x)
        best = min(best, value)
        slope += jump
        x = t
    require(slope >= 0, 'final derivative')
    return best


def dynamic(high, gain):
    changes = []
    initial = slope = F(0)
    for e in high:
        x = A+e.s
        z = 1-e.lam+e.gam
        # (1-lam)d + gain - z(d-x)_+ + z(d-x-gain/z)_+
        initial += e.p*gain
        slope += e.p*(1-e.lam)
        changes.extend(((x, -e.p*z), (x+gain/z, e.p*z)))
    return sweep(initial, slope, changes)


def certify(rows, show):
    ambient(rows)
    exps = list(experiments(rows))
    require(sum(e.p for e in exps) == 1, 'active weights')
    # Each label is tested separately. The B,g part is affine on every
    # polygon and the d part is independent of the polygon variables.
    nodes = [(b, g, [e.p*base(e, 1, b, g) for e in exps],
                    [e.p*base(e, len(rows)+1, b, g) for e in exps])
             for b, g in vertices()]
    gaps = []
    count = 0
    for u in range(1, len(rows)+2):
        high = [e for e in exps if e.i < u]
        gain = A+rows[u-2].s-rows[-1].s/2 if high else F(0)
        inf_d = dynamic(high, gain)
        count += 2*len(high)
        inf_bg = min(sum(y if e.i < u else x for x, y, e in zip(low, hi, exps))
                     for b, g, low, hi in nodes)
        gaps.append(inf_d+inf_bg-TARGET)
    worst = min(gaps)
    require(worst > MARGIN, 'label margin')
    if show:
        print(f'A = {A}, scales = {len(rows)}, experiments = {len(exps)}')
        print(f'Single = {sum(e.gam == 0 for e in exps)}, '
              f'blend = {sum(e.gam == 1 for e in exps)}')
        print(f'nu = {NU}, t = {T}, c = {C}, h = {TARGET}')
        print(f'B_min = {B0}, B_mid = {B1}, B_end = {B2}')
        print(f'lambda_2 = {L2}, shuffle gap = {2*X2-L2*T-max(2,C*L2)*NU}')
        print(f'Thinning gap = {rows[0].s-rows[-1].s/2-NU}')
        print(f'Labels = {len(gaps)}, vertices per label = {len(nodes)}, '
              f'derivative changes with multiplicity = {count}')
        print(f'All decimals below are rounded down. Required margin = {MARGIN}')
        print(f'Minimum alpha >= {lower(min(e.alpha for e in exps))}')
        print(f'Minimum low tail slope >= {lower(min(1-e.k*SIGMA-e.slope for e in exps))}')
        print(f'Minimum gap >= {lower(worst)} at label {gaps.index(worst)+1}')
    return worst


def transfer():
    r0, r = F('1.2'), F('1.72')
    c0, c1 = F('2.0000001'), F(10**8)
    ub = F('1.0000001')
    z = 1-c0/c1
    tc, tc2 = F('1.56'), F('1.57')
    delta, d0 = NU+F('0.0001'), F('1.32')
    require(1-A/2 < NU < F(1, 2) and 1 < r0 < r < A and r+NU < 2, 'contact')
    require(2 < c0 < 3 and c0 < c1 and 3*z > c0, 'mask')
    require(1 < ub < min(T, r) and 1+2*NU < tc < tc2 < r, 'contacts')
    require(1+NU < T and NU < delta and T+4*delta < r, 'merger')
    require(T+delta < d0 < tc-NU and T+delta < tc-2*NU, 'row')
    for name, u in [('Bounded', ub), ('Growing', F(1))]:
        gap = (3-(3-C)*u/T)*z-c0
        require(gap > 0, name)
        print(f'{name} contact gap >= {lower(gap)}')


def controls(rows):
    trials = [
        ('order', [rows[1], rows[0]]+rows[2:]),
        ('normalization', [replace(rows[0], blend=rows[0].blend+1)]+rows[1:]),
        ('thinning', [replace(rows[0], s=F('.4'))]+rows[1:]),
        ('label margin', [replace(x, single=x.single+x.blend, blend=0) for x in rows]),
        ('label margin', [replace(x, blend=x.single+x.blend, single=0) for x in rows]),
    ]
    for expected, values in trials:
        try:
            certify(values, False)
        except Rejected as error:
            require(str(error) == expected, f'expected {expected}, saw {error}')
        else:
            raise Rejected(f'accepted control for {expected}')
    require(sweep(F(6), F(2), [(F(1), F(-5)), (F(3), F(4))]) == 2,
            'interior minimum')
    print(f'Negative controls passed ({len(trials)} rejections and one interior minimum)')


if __name__ == '__main__':
    data = read()
    certify(data, True)
    transfer()
    controls(data)
    print('PASS')
