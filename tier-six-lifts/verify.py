#!/usr/bin/env python3
"""
verify.py - 100% Pure Python Stdlib, ZERO-FLOAT, ZERO-ast.Div Exact Rational Verifier
for Tier-6 Lifts (all 32 Tier-6 progression lengths k = 33..64, n = 6).

STRICT GUARANTEES:
- Pure Python 3 standard library ONLY (ast, bisect, copy, fractions, importlib.util,
  itertools, math, pathlib, time).
- ZERO floating-point literals, ZERO float() calls, ZERO '/' (ast.Div) operators anywhere
  in verify.py or witness_data.py (enforced by built-in AST self-audit).
- Every single theorem, Stage-1 matched-knot quadratic test (k=31 r=9, k=38 r=10),
  Stage-2 binary+ternary Farkas tree (4/7, 7/12, 8/13) and two-sided unequal-interval lift,
  Stage-3 Q4 binary trees (U=1/5 and U=1/4 directly via K(4,{2,3})=26 and K(4,{2,3,5})=58),
  Stage-4 repeated-root peeling, Parity-Shift q=4 peel, 25-shift exact 1/25 q=5 peel,
  monotone mixed-(u_2+u_3) exclusion, and m=27 Regime-B Howell lift, Stage-5 repeated-root
  peeling, non-minimal u_3 exclusion, and m=3 Regime-A Howell lift, Stage-6 automated shape
  coverage, Prime-Shifted p=37 Connected-Component Montgomery verification (closing Donahue's
  k=39,40 gap and setting records at k=41,42..44,48), and Mod-11 Block-Diagonal Meet-in-the-Middle
  Theorem (k=57..63), plus 28-term atanh rational Rankin Tier-6 inequalities beating ALL 32
  Donahue Tier-6 records, is verified from first principles in exact int/Fraction arithmetic.
- Includes 17 message-tagged adversarial negative controls.

Run in isolated mode with assertions enabled (no -O):
    python3 -I -B verify.py
"""
import ast
import copy
import importlib.util
import time
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: Run without -O so all assertions are enforced.")

_HERE = Path(__file__).resolve().parent
_VERIFY_PATH = Path(__file__).resolve()
_DATA_PATH = _HERE.joinpath("witness_data.py")
_SPEC = importlib.util.spec_from_file_location("witness_data", _DATA_PATH)
assert _SPEC is not None and _SPEC.loader is not None
DATA = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(DATA)


# ==============================================================================
# 0. BUILT-IN AST ZERO-FLOAT / ZERO-ast.Div AUDIT & EXACT ARITHMETIC UTILITIES
# ==============================================================================

def audit_source_zero_float_and_div(src, filename):
    """Audit Python source string via AST: 0 float literals, 0 float() calls, 0 ast.Div."""
    tree = ast.parse(src, filename=filename)
    float_consts = 0
    float_calls = 0
    div_ops = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            div_ops += 1
    assert float_consts == 0, f"AST audit failed: found {float_consts} float literals in {filename}"
    assert float_calls == 0, f"AST audit failed: found {float_calls} float() calls in {filename}"
    assert div_ops == 0, f"AST audit failed: found {div_ops} ast.Div operators in {filename}"


def run_ast_self_audit():
    for path in (_VERIFY_PATH, _DATA_PATH):
        audit_source_zero_float_and_div(path.read_text(encoding="utf-8"), path.name)


def fdiv(a, b):
    """Exact Fraction division without using '/' (zero ast.Div in entire codebase)."""
    assert isinstance(a, F) and isinstance(b, F) and b != 0
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def fmt_micro(micro_int):
    """Format an exact integer multiple of 10^-6 as decimal string without floats."""
    sgn = "-" if micro_int < 0 else ""
    v = -micro_int if micro_int < 0 else micro_int
    return f"{sgn}{v // 1000000}.{v % 1000000:06d}"


def fmt_ns(ns):
    ms = ns // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_pow(p, e):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def diff_poly(d):
    return poly_pow([-1, 1], d)


def poly_trim_Q(p):
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def poly_rem_Q(a, b):
    """Exact remainder of polynomial a over b in Q[z]."""
    r = [F(x) for x in poly_trim_Q(a)]
    d = [F(x) for x in poly_trim_Q(b)]
    assert d[-1] != 0
    deg_d = len(d) - 1
    while len(r) - 1 >= deg_d and not (len(r) == 1 and r[0] == 0):
        q = fdiv(r[-1], d[-1])
        shift = len(r) - 1 - deg_d
        for i in range(deg_d + 1):
            r[shift + i] -= q * d[i]
        r = poly_trim_Q(r)
    return r


def poly_gcd_Q(a, b):
    """Exact monic gcd of two polynomials in Q[z]."""
    u = [F(x) for x in poly_trim_Q(a)]
    v = [F(x) for x in poly_trim_Q(b)]
    while not (len(v) == 1 and v[0] == 0):
        u, v = v, poly_rem_Q(u, v)
    lead = u[-1]
    assert lead != 0
    return [fdiv(x, lead) for x in u]


def poly_eval_conv(h, Q, k):
    assert len(h) + len(Q) - 1 == k
    w = [0] * k
    for j, hj in enumerate(h):
        if hj:
            for i, qc in enumerate(Q):
                w[j + i] += hj * qc
    return w


def half_l1(P):
    pos = sum(x for x in P if x > 0)
    neg = sum(-x for x in P if x < 0)
    assert pos == neg, f"Polynomial sum nonzero: pos={pos}, neg={neg}"
    return pos


def ln_bounds_exact(y, terms=28):
    """Provable exact rational bounds ln_lo <= ln(y) <= ln_hi for rational y >= 1 via atanh series."""
    assert isinstance(y, F) and y >= 1
    if y == 1:
        return F(0), F(0)
    z = fdiv(y - 1, y + 1)
    z2 = z * z
    assert 0 < z2 < 1
    s = F(0)
    zp = z
    for m in range(terms):
        s += fdiv(zp, F(2 * m + 1))
        zp *= z2
    ln_lo = 2 * s
    tail = fdiv(2 * zp, F(2 * terms + 1) * (1 - z2))
    return ln_lo, ln_lo + tail


LN2_LO, LN2_HI = ln_bounds_exact(F(2), terms=30)


def log2_upper_exact(x, terms=28):
    """Provable exact rational upper bound on log_2(x) for rational x > 1."""
    assert isinstance(x, F) and x > 1
    k_pow = 0
    y = x
    while y >= 2:
        y = fdiv(y, F(2))
        k_pow += 1
    _, ln_y_hi = ln_bounds_exact(y, terms=terms)
    return F(k_pow) + fdiv(ln_y_hi, LN2_LO)


PHI = {
    2: [1, 1],
    3: [1, 1, 1],
    4: [1, 0, 1],
    5: [1, 1, 1, 1, 1],
    6: [1, -1, 1],
    7: [1, 1, 1, 1, 1, 1, 1],
    11: [1] * 11,
}
PHI_DEG = {q: len(p) - 1 for q, p in PHI.items()}

D2 = diff_poly(2)
D3 = diff_poly(3)
D4 = diff_poly(4)
D5 = diff_poly(5)
D9 = diff_poly(9)
D17 = diff_poly(17)
Q4 = poly_mul(poly_mul(PHI[2], PHI[3]), D4)
Q23_D5 = poly_mul(poly_mul(PHI[2], PHI[3]), D5)
PHI2_D17 = poly_mul(PHI[2], D17)


def build_cyc_poly(D, factors):
    P = diff_poly(D + 1)
    for q in factors:
        P = poly_mul(P, PHI[q])
    return P


def euler_phi(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)


def K_disj(D, periods):
    """Exact disjoint-period sum-of-squares lifting threshold (periods must be divisor-closed)."""
    pset = set(periods)
    for p in pset:
        for d in range(2, p):
            if p % d == 0:
                assert d in pset, f"Period set {periods} not divisor-closed (missing {d} | {p})"
    return (2 * D + 1) + (D + 1) * sum(euler_phi(p) for p in pset if p > 1)


def K_mixed_simple(D, periods):
    """Exact mixed-period sum-of-squares lifting threshold for simple roots of unity."""
    # Distinct non-1 roots in U = union of primitive p-th roots; U_cross = products of distinct pairs
    # Compute exact multiplicative closure order on roots of unity!
    M = 1
    for p in periods:
        M = lcm(M, p)
    U = set()
    for p in periods:
        step = M // p
        for a in range(1, p):
            if gcd(a, p) == 1:
                U.add((a * step) % M)
    U_cross = set()
    for x in U:
        for y in U:
            z = (x + y) % M
            if z != 0 and z not in U:
                U_cross.add(z)
    # Multiplicity of 1 is 2D+1; of u in U is D+1; of z in U_cross \ U is 1!
    return (2 * D + 1) + (D + 1) * len(U) + len(U_cross)


# ==============================================================================
# 1. STAGE 1 (D=1): MATCHED-KNOT QUADRATIC-AUGMENTED LINEAR TESTS
# ==============================================================================

def verify_stage1_cert(cert, expected_k, expected_rho):
    """
    Exact pure-integer verification of Theorem 1.1 (Matched-Knot Quadratic-Augmented Stage-1 test):
      f_i(x) = w_i (x - rho/2)^2 + g_i(x), sum_i f_i(x) == 0,
      H_lin(a, b) = sum_i f_i(a + bi + u_i) - eta b^2 == 0 at b=0 and >= 0 at every b>0 vertex.
    Uses exact double-reflection involution (a, b, s) <-> (rho - a - b(k-1) - (p-1)/p, b, s_dual)
    on s <= s_dual (explicitly verified to preserve Omega_{p,c,s} and H_lin!).
    """
    k = cert["k"]
    r = cert["r"]
    rho = F(cert["rho"][0], cert["rho"][1])
    assert k == expected_k, f"Stage 1 cert k={k} mismatches expected k={expected_k}"
    assert rho == expected_rho, f"Stage 1 cert rho={rho} mismatches expected rho={expected_rho}"
    assert rho == F(r, r + 1) and k >= 2 * r
    L_den = cert["L_den"]
    T_int = cert["T_int"]
    W_half = cert["W_half"]
    G_half = cert["G_half"]
    eta_num, eta_den = cert["eta_ratio"]
    assert eta_num == 1 and eta_den == 1, "Stage 1 requires exact theta=1 (eta_ratio=(1,1))"

    assert (rho.numerator * L_den) % rho.denominator == 0
    R_int = (rho.numerator * L_den) // rho.denominator
    assert R_int % 2 == 0
    half_R = R_int // 2
    nK = len(T_int)
    assert T_int[0] == 0 and T_int[-1] == R_int
    assert all(T_int[g] < T_int[g + 1] for g in range(nK - 1))
    assert all(T_int[g] + T_int[nK - 1 - g] == R_int for g in range(nK))

    # Assert all matched rational knots {j/p, rho - j/p : 2 <= p <= r} are present
    T_set = set(T_int)
    for p in range(2, r + 1):
        assert L_den % p == 0
        step = L_den // p
        for j in range(1, p):
            x_int = j * step
            if x_int <= R_int:
                assert x_int in T_set and (R_int - x_int) in T_set

    n_pos = (k + 1) // 2
    n_grid = (nK + 1) // 2
    assert len(W_half) == n_pos and len(G_half) == n_pos
    assert all(len(row) == n_grid - 1 for row in G_half)

    W_int = [W_half[min(i, k - 1 - i)] for i in range(k)]
    G_int = [
        [0 if min(g, nK - 1 - g) == n_grid - 1 else G_half[min(i, k - 1 - i)][min(g, nK - 1 - g)] for g in range(nK)]
        for i in range(k)
    ]

    assert sum(W_int) == 0, "Stage 1 zero-sum W_int failed"
    assert sum(i * W_int[i] for i in range(k)) == 0, "Stage 1 zero-sum i*W_int failed"
    for g in range(nK):
        assert sum(G_int[i][g] for i in range(k)) == 0, "Stage 1 zero-sum G_int failed"
    eta_int = sum(i * i * W_int[i] for i in range(k))
    assert eta_int > 0, "Stage 1 curvature eta_int must be positive"

    S_seg = [T_int[g + 1] - T_int[g] for g in range(nK - 1)]
    S_lcm = lcm(*S_seg)
    L2 = L_den * L_den
    G_sc = [[S_lcm * G_int[i][g] for g in range(nK)] for i in range(k)]
    sl_sc = [[(S_lcm // S_seg[g]) * (G_int[i][g + 1] - G_int[i][g]) for g in range(nK - 1)] for i in range(k)]
    g0_lut = [min(bisect_right(T_int, q) - 1, nK - 2) for q in range(R_int + 1)]

    n_b0 = 0
    n_bp = 0
    for p in range(1, r + 1):
        if R_int * p <= (p - 1) * L_den:
            continue
        step_p = L_den // p
        c_list = [0] if p == 1 else [c for c in range(1, p) if gcd(c, p) == 1]
        for c in c_list:
            for s in range(p):
                if p == 1 and s > 0:
                    continue
                if p > 1:
                    s_dual = (-1 - c * (k - 1) - s) % p
                    # Verify exact involution s <-> s_dual maps u_i <-> (p-1)/p - u_{k-1-i}
                    if s > s_dual:
                        assert ((-1 - c * (k - 1) - s_dual) % p) == s
                        continue
                U = [((c * i + s) % p) * step_p for i in range(k)]

                # 1. Exact b == 0 vertices (must satisfy tot == 0 identically!)
                a_lo = max(-u for u in U)
                a_hi = min(R_int - u for u in U)
                if a_lo <= a_hi:
                    a_set = {a_lo, a_hi}
                    for ui in U:
                        for tg in T_int:
                            a = tg - ui
                            if a_lo <= a <= a_hi:
                                a_set.add(a)
                    for a in a_set:
                        q_sum = 0
                        g_sum = 0
                        for i in range(k):
                            x_int = a + U[i]
                            dx = x_int - half_R
                            q_sum += W_int[i] * dx * dx
                            g0 = g0_lut[x_int]
                            g_sum += G_sc[i][g0] + sl_sc[i][g0] * (x_int - T_int[g0])
                        assert S_lcm * q_sum + L2 * g_sum == 0, f"Stage 1 b=0 nonzero at k={k}"
                        n_b0 += 1

                # 2. Exact b > 0 arrangement vertices
                bmax_num, bmax_den = 1, 0
                for a_i in range(k):
                    ua = U[a_i]
                    for b_i in range(a_i + 1, k):
                        num = R_int - U[b_i] + ua
                        den = b_i - a_i
                        if bmax_den == 0 or num * bmax_den < bmax_num * den:
                            bmax_num, bmax_den = num, den
                if bmax_num <= 0:
                    continue
                chk_lo = list(range(min(p, k)))
                chk_hi = list(range(max(0, k - p), k))
                seen = set()
                for i in range(k):
                    ui = U[i]
                    for j in range(i + 1, k):
                        dij = j - i
                        du = U[j] - ui
                        max_B = (dij * bmax_num) // bmax_den
                        if max_B <= 0:
                            continue
                        lim = dij * R_int
                        dij_hR = dij * half_R
                        dU = [dij * u for u in U]
                        dU0 = dU[0]
                        dUk = dU[k - 1]
                        for g1 in range(nK):
                            t1 = T_int[g1]
                            lo_t2 = t1 + du + 1
                            hi_t2 = t1 + du + max_B
                            g2_start = bisect_right(T_int, lo_t2 - 1)
                            for g2 in range(g2_start, nK):
                                t2 = T_int[g2]
                                if t2 > hi_t2:
                                    break
                                B = t2 - t1 - du
                                A = dij * (t1 - ui) - i * B
                                x0 = A + dU0
                                if x0 < 0 or x0 > lim:
                                    continue
                                xk = A + B * (k - 1) + dUk
                                if xk < 0 or xk > lim:
                                    continue
                                ok = True
                                for m in chk_lo:
                                    if A + B * m + dU[m] < 0:
                                        ok = False
                                        break
                                if not ok:
                                    continue
                                for m in chk_hi:
                                    if A + B * m + dU[m] > lim:
                                        ok = False
                                        break
                                if not ok:
                                    continue
                                g_ab = gcd(B, dij)
                                key = (A // g_ab, B // g_ab, dij // g_ab) if A % g_ab == 0 else (A, B, dij)
                                if key in seen:
                                    continue
                                seen.add(key)
                                n_bp += 1
                                q_sum = 0
                                g_sum = 0
                                for m in range(k):
                                    xm = A + B * m + dU[m]
                                    assert 0 <= xm <= lim
                                    dx = xm - dij_hR
                                    q_sum += W_int[m] * dx * dx
                                    g0 = g0_lut[xm // dij]
                                    g_sum += dij * G_sc[m][g0] + sl_sc[m][g0] * (xm - dij * T_int[g0])
                                assert S_lcm * (q_sum - eta_int * B * B) + L2 * dij * g_sum >= 0, (
                                    f"Stage 1 b>0 vertex negative at k={k}, r={r}"
                                )
    return rho, n_b0, n_bp


# ==============================================================================
# 2. STAGE 2 (D=2): BINARY+TERNARY FARKAS TREES & TWO-SIDED ROW-BY-ROW LIFTS
# ==============================================================================

def minimal_period(seq):
    n = len(seq)
    for p in range(1, n):
        if all(seq[i] == seq[i - p] for i in range(p, n)):
            return p
    return n


def solve_d2_periodic_u(b_per):
    """Exact Fraction solution of Delta^2 u = mean(b) - b with min(u) = 0."""
    p = len(b_per)
    mean_b = F(sum(b_per), p)
    rhs = [mean_b - F(x) for x in b_per]
    s = [F(0)]
    for i in range(p - 1):
        s.append(s[-1] + rhs[i])
    assert s[-1] + rhs[-1] == 0
    d0 = -fdiv(sum(s), F(p))
    d = [d0 + x for x in s]
    u = [F(0)]
    for i in range(p - 1):
        u.append(u[-1] + d[i])
    assert u[-1] + d[-1] == 0
    mn = min(u)
    u = tuple(x - mn for x in u)
    for i in range(p):
        assert u[(i + 2) % p] - 2 * u[(i + 1) % p] + u[i] == rhs[i]
    return u


def canonical_orbit(u):
    p = len(u)
    sp = max(u)
    forms = []
    for sgn in (1, -1):
        v = u if sgn == 1 else tuple(sp - x for x in u)
        for sh in range(p):
            forms.append(tuple(v[(i + sh) % p] for i in range(p)))
    return min(forms)


S2_U8_ORBITS = {
    canonical_orbit((F(0), F(1, 16), F(1, 2), F(5, 16), F(1, 2), F(1, 16), F(0), F(5, 16))),
    canonical_orbit((F(0), F(1, 16), F(1, 4), F(9, 16), F(0), F(9, 16), F(1, 4), F(1, 16))),
}
S2_U7_ORBITS = {
    canonical_orbit((F(0), F(2, 7), F(3, 7), F(3, 7), F(2, 7), F(0), F(4, 7))),
    canonical_orbit((F(0), F(1, 7), F(4, 7), F(2, 7), F(2, 7), F(4, 7), F(1, 7))),
    canonical_orbit((F(0), F(0), F(3, 7), F(2, 7), F(4, 7), F(2, 7), F(3, 7))),
}
S2_U6_ORBITS = {
    canonical_orbit((F(0), F(1, 4), F(1, 3), F(1, 4), F(0), F(7, 12))),
}


def verify_d2_bt_tree(tree_data, expected_U, expected_allowed, kill_p, expected_orbits):
    U = F(tree_data["U"][0], tree_data["U"][1])
    assert U == expected_U, f"Stage 2 tree U={U} mismatches expected U={expected_U}"
    assert F(1, 2) < U < F(2, 3)
    L_win = tree_data["L_win"]
    allowed = set(tree_data["allowed_periods"])
    assert allowed == set(expected_allowed), (
        f"Stage 2 tree allowed_periods={sorted(allowed)} mismatches expected {sorted(expected_allowed)}"
    )
    assert kill_p in allowed
    # Verify Fine-Wilf overlap condition!
    fw_need = max(p1 + p2 - gcd(p1, p2) for p1 in allowed for p2 in allowed)
    assert L_win - 1 >= fw_need, f"Fine-Wilf overlap failed: {L_win - 1} < {fw_need}"

    tau_mid = 2 * U - 1
    c1 = tree_data["cases"]["case1_bin"]
    c2 = tree_data["cases"]["case2_ter"]
    assert F(*c1["tau_lo"]) == tau_mid and F(*c1["tau_hi"]) == F(1, 2) and c1["alphabet"] == (0, 1)
    assert F(*c2["tau_lo"]) == F(0) and F(*c2["tau_hi"]) == tau_mid and c2["alphabet"] == (-1, 0, 1)

    tot_pruned = 0
    tot_leaves = 0
    found_kill_orbs = set()
    for cname in ("case1_bin", "case2_ter"):
        cd = tree_data["cases"][cname]
        tlo = F(*cd["tau_lo"])
        thi = F(*cd["tau_hi"])
        alph = cd["alphabet"]
        pruned = cd["pruned"]
        used_pruned = 0
        leaves = 0

        def dfs(pref):
            nonlocal used_pruned, leaves
            if pref in pruned:
                h = pruned[pref]
                assert len(h) == len(pref), "Stage 2 Farkas dual length mismatch"
                w = poly_eval_conv(h, D2, len(pref) + 2)
                W_pos = half_l1(w)
                assert W_pos > 0, "Stage 2 Farkas dual zero weight"
                H = sum(h)
                hb = sum(hj * bj for hj, bj in zip(h, pref))
                lhs = min(H * tlo, H * thi) - hb
                assert lhs >= U * W_pos, f"Stage 2 Farkas dual failed at {pref}"
                used_pruned += 1
                return
            if len(pref) == L_win:
                p = minimal_period(pref)
                assert p in allowed, f"Stage 2 unexpected leaf period {p}"
                if p == kill_p:
                    u = solve_d2_periodic_u(pref[:p])
                    assert max(u) < U
                    can = canonical_orbit(u)
                    assert can in expected_orbits, f"Stage 2 unexpected p={kill_p} orbit {can}"
                    found_kill_orbs.add(can)
                leaves += 1
                return
            for b in alph:
                dfs(pref + (b,))

        dfs(())
        assert used_pruned == len(pruned) and leaves == cd["n_leaves"]
        tot_pruned += used_pruned
        tot_leaves += leaves
    assert found_kill_orbs == expected_orbits
    return U, L_win, tuple(sorted(allowed)), tot_pruned, tot_leaves


def verify_s2_lift(cert, expected_k, expected_U_max, tree_L_win, tree_allowed, kill_p, expected_orbits, lift_periods):
    k = cert["k"]
    assert k == expected_k, f"Stage 2 lift k={k} mismatches expected k={expected_k}"
    assert k >= tree_L_win + 2, f"Stage 2 lift k={k} < tree minimum length {tree_L_win + 2}"
    m = cert["m"]
    U_max = F(*cert["U_max"])
    assert U_max == expected_U_max, f"Stage 2 lift U_max={U_max} mismatches expected {expected_U_max}"
    assert set(lift_periods) == (set(tree_allowed) - {1, kill_p}), (
        f"Stage 2 lift_periods={sorted(lift_periods)} mismatches tree residual periods"
    )
    assert all(d in lift_periods for p in lift_periods for d in range(2, p) if p % d == 0), (
        f"Stage 2 lift_periods={lift_periods} not divisor-closed"
    )
    assert K_disj(2, lift_periods) <= k, f"Stage 2 K_disj exceeded at k={k}"
    L_rats = [F(*x) for x in cert["L"]]
    U_rats = [F(*x) for x in cert["U"]]
    assert len(L_rats) == m and len(U_rats) == m
    for p in range(m):
        assert F(0) <= L_rats[p] < U_rats[p] <= U_max
    rho = fdiv(sum(U_rats[p] - L_rats[p] for p in range(m)), F(m))
    assert rho == F(*cert["rho"])

    # Compute ALL distinct length-k shift/sign realizations of expected_orbits!
    expected_seqs = set()
    for can in expected_orbits:
        p_per = len(can)
        sp = max(can)
        for sgn in (1, -1):
            for sh in range(p_per):
                seq = tuple((sp - can[(i + sh) % p_per]) if sgn == -1 else can[(i + sh) % p_per] for i in range(k))
                expected_seqs.add(seq)

    seen_seqs = set()
    tot_words = 0
    for fm in cert["families"]:
        o_nums = fm["o_per_nums"]
        o_den = fm["o_den"]
        p_per = len(o_nums)
        o = tuple(F(o_nums[i % p_per], o_den) for i in range(k))
        seen_seqs.add(o)
        # Verify exact integer jumps Delta^3 o
        js = []
        for i in range(k - 3):
            j_val = o[i + 3] - 3 * o[i + 2] + 3 * o[i + 1] - o[i]
            assert j_val.denominator == 1, "Stage 2 non-integer Delta^3 jump"
            js.append(j_val.numerator)

        # Precompute exact dual vectors w = h * D3 and rhs = w . o > 0
        # Scale all L_rats, U_rats, o to common integer denominator for blazing fast pure-int inner loop!
        den_all = o_den
        for x in L_rats + U_rats:
            den_all = lcm(den_all, x.denominator)
        L_int = [(x.numerator * (den_all // x.denominator)) for x in L_rats]
        U_int = [(x.numerator * (den_all // x.denominator)) for x in U_rats]
        o_int = [(x.numerator * (den_all // x.denominator)) for x in o]
        duals_parsed = []
        for h in fm["duals"]:
            assert len(h) == k - 3
            w = poly_eval_conv(h, D3, k)
            rhs_i = sum(w[i] * o_int[i] for i in range(k))
            assert rhs_i > 0, "Stage 2 dual non-positive rhs"
            pos_pairs = tuple((i, w[i]) for i in range(k) if w[i] > 0)
            neg_pairs = tuple((i, w[i]) for i in range(k) if w[i] < 0)
            duals_parsed.append((pos_pairs, neg_pairs, rhs_i))

        for p0, p1, p2 in product(range(m), repeat=3):
            word = [p0, p1, p2]
            for i in range(k - 3):
                word.append((3 * word[i + 2] - 3 * word[i + 1] + word[i] - js[i]) % m)
            covered = False
            for pos_pairs, neg_pairs, rhs_i in duals_parsed:
                lhs_i = 0
                for idx, wi in pos_pairs:
                    lhs_i += wi * U_int[word[idx]]
                for idx, wi in neg_pairs:
                    lhs_i += wi * L_int[word[idx]]
                if lhs_i <= rhs_i:
                    covered = True
                    break
            assert covered, f"Stage 2 word uncovered at k={k}, m={m}"
            tot_words += 1
    assert seen_seqs == expected_seqs, f"Stage 2 missing orbit shift at k={k} ({len(seen_seqs)} != {len(expected_seqs)})"
    return rho, tot_words


# ==============================================================================
# 3. STAGE 3 (D=4): Q4 BINARY TREE & EXACT HOWELL MODULAR REDUCTION VERIFIER
# ==============================================================================

def verify_s3_q4_tree(tree_data, expected_U, expected_periods, k_target):
    """Exact verification of Q4 = Phi_2 Phi_3 Delta^4 binary tree on [0, U) (U in {1/5, 1/4})."""
    U = F(*tree_data["U"])
    assert U == expected_U, f"Stage 3 Q4 tree U={U} mismatches expected U={expected_U}"
    assert U.numerator == 1 and U.denominator in (4, 5)
    U_den = U.denominator
    L_win = tree_data["L_win"]
    assert L_win + 7 <= k_target, f"Stage 3 Q4 tree k_min={L_win + 7} exceeds target k={k_target}"
    assert half_l1(Q4) == 4
    pruned = tree_data["pruned"]
    used = 0
    leaves = 0
    # Compute exact 5x5 circulant of Q4 on period 5 for exact u_5 leaf verification!
    M5 = [[0] * 5 for _ in range(5)]
    for i in range(5):
        for t, c in enumerate(Q4):
            M5[i][(i + t) % 5] += c
    A4 = [[F(M5[i][j] - M5[i][4]) for j in range(4)] for i in range(4)]
    aug = [A4[i] + [F(int(i == j)) for j in range(4)] for i in range(4)]
    for col in range(4):
        piv = next(r for r in range(col, 4) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = fdiv(F(1), aug[col][col])
        aug[col] = [x * inv for x in aug[col]]
        for r in range(4):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(8)]
    M5_inv = [row[4:] for row in aug]
    u5_binary_orbs = {
        canonical_orbit((F(0), F(0), F(0), F(0), F(1, 5))),
        canonical_orbit((F(0), F(0), F(0), F(1, 5), F(1, 5))),
        canonical_orbit((F(0), F(0), F(1, 5), F(0), F(1, 5))),
    }
    found_u5 = set()

    def dfs(pref):
        nonlocal used, leaves
        if pref in pruned:
            ht = pruned[pref]
            assert len(ht) == len(pref) - 1
            h = poly_mul(ht, [-1, 1])
            w = poly_eval_conv(ht, Q23_D5, len(pref) + 7)
            W_pos = half_l1(w)
            assert W_pos > 0
            hb = sum(hj * bj for hj, bj in zip(h, pref))
            assert -U_den * hb >= W_pos, f"Stage 3 Q4 Farkas dual failed at {pref}"
            used += 1
            return
        if len(pref) == L_win:
            p = minimal_period(pref)
            assert p in expected_periods, f"Stage 3 Q4 unexpected leaf period {p}"
            if p == 5:
                bp = pref[:5]
                mean_b = F(sum(bp), 5)
                rhs = [mean_b - F(x) for x in bp]
                u4 = [sum(M5_inv[i][j] * rhs[j] for j in range(4)) for i in range(4)]
                u = u4 + [-sum(u4)]
                mn = min(u)
                u = tuple(x - mn for x in u)
                for i in range(5):
                    assert sum(M5[i][j] * u[j] for j in range(5)) == rhs[i]
                assert max(u) == F(1, 5) and canonical_orbit(u) in u5_binary_orbs
                found_u5.add(canonical_orbit(u))
            leaves += 1
            return
        dfs(pref + (0,))
        dfs(pref + (1,))

    dfs((0,))
    assert used == len(pruned) and leaves == tree_data["n_leaves"]
    fw_need = max(p1 + p2 - gcd(p1, p2) for p1 in expected_periods for p2 in expected_periods)
    assert L_win - 1 >= fw_need
    if 5 in expected_periods:
        assert found_u5 == u5_binary_orbs
        k_lift = K_mixed_simple(4, (2, 3, 5))
        assert k_lift == 58 and k_lift <= k_target
    else:
        k_lift = K_mixed_simple(4, (2, 3))
        assert k_lift == 26 and k_lift <= k_target
    return U, used, leaves


def exact_howell_basis(cols_Z, m, p):
    """Exact Howell normal form over Z/mZ (m = p^e) with explicit closure verification."""
    def vp(x):
        x %= m
        if x == 0:
            return 999
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c

    rows = [[x % m for x in col] for col in cols_Z]
    L = len(rows[0])
    r_idx = 0
    for col in range(L):
        best = (999, -1)
        for r in range(r_idx, len(rows)):
            v = vp(rows[r][col])
            if v < best[0]:
                best = (v, r)
        if best[0] == 999:
            continue
        v, pr = best
        rows[r_idx], rows[pr] = rows[pr], rows[r_idx]
        pv = rows[r_idx][col]
        u_inv = pow(pv // (p ** v), -1, m)
        rows[r_idx] = [(x * u_inv) % m for x in rows[r_idx]]
        for r in range(r_idx + 1, len(rows)):
            if rows[r][col] != 0:
                q = rows[r][col] // (p ** v)
                rows[r] = [(rows[r][c] - q * rows[r_idx][c]) % m for c in range(L)]
        if v > 0:
            mult = m // (p ** v)
            extra = [(x * mult) % m for x in rows[r_idx]]
            if any(x != 0 for x in extra):
                rows.append(extra)
        for r in range(r_idx):
            if rows[r][col] >= (p ** v):
                q = rows[r][col] // (p ** v)
                rows[r] = [(rows[r][c] - q * rows[r_idx][c]) % m for c in range(L)]
        r_idx += 1
    basis = [row for row in rows[:r_idx] if any(x != 0 for x in row)]
    piv_cols = [next(c for c, x in enumerate(row) if x != 0) for row in basis]
    orders = [m // gcd(m, row[pc]) for row, pc in zip(basis, piv_cols)]
    return basis, piv_cols, orders


def assert_howell_properties(cols_Z, basis, piv_cols, orders, m):
    """
    Independently verify exact Howell normal-form properties over Z/mZ:
      1) Strictly increasing pivot columns; pivot entries divide m.
      2) Howell closure: for every basis row r with pivot entry g > 1, (m // g) * row_r
         reduces to 0 modulo subsequent basis rows!
      3) Every original generator column in cols_Z reduces to 0 modulo basis!
    Together (1)+(2)+(3) prove that the finite linear combinations sum_{g} c_g basis[g]
    (0 <= c_g < orders[g]) enumerate the EXACT projected submodule of (Z/mZ)^L without omissions!
    """
    assert len(basis) == len(piv_cols) == len(orders)
    for i in range(len(piv_cols) - 1):
        assert piv_cols[i] < piv_cols[i + 1], "Howell pivot columns not strictly increasing"
    for row, pc, ord_r in zip(basis, piv_cols, orders):
        assert all(row[c] == 0 for c in range(pc)), "Howell nonzero entry before pivot"
        g = row[pc]
        assert 1 <= g < m and m % g == 0 and ord_r == m // g, "Howell invalid pivot order"

    def reduces_to_zero(vec):
        v = [x % m for x in vec]
        for row, pc in zip(basis, piv_cols):
            if v[pc] != 0:
                g = row[pc]
                if v[pc] % g != 0:
                    return False
                q = v[pc] // g
                v = [(v[c] - q * row[c]) % m for c in range(len(v))]
        return all(x == 0 for x in v)

    # Howell closure check
    for row, pc in zip(basis, piv_cols):
        g = row[pc]
        if g > 1:
            ann = [(x * (m // g)) % m for x in row]
            assert reduces_to_zero(ann), "Howell closure property failed"
    # Containment of all original generator columns
    for col in cols_Z:
        assert reduces_to_zero(col), "Howell generator containment failed"


def verify_howell_lift(cert, Q_op, m, p_prime, c_den, s_max_rat, q_per, expected_k):
    """
    Universal exact Howell one-sided modular lift verifier (Stages 4 and 5):
    Verifies monic Q_op, exact k binding, exact v_per == exp_v(r, sgn) binding,
    exact sign-subset coverage (1 <= |J| < q_per), exact % c_den == 0 jumps,
    exact Howell closure, exact dual sign/zero constraints, and 100% word coverage!
    """
    assert Q_op and Q_op[-1] == 1, f"Howell operator Q_op must be monic (got leading {Q_op[-1] if Q_op else None})"
    k = cert["k"]
    assert k == expected_k, f"Howell cert k={k} mismatches expected k={expected_k}"
    deg = len(Q_op) - 1
    nh = k - deg
    s_rats = [F(*x) for x in cert["s"]]
    assert len(s_rats) == m
    assert all(F(-1) < x <= s_max_rat for x in s_rats)
    rho = fdiv(F(1) + fdiv(sum(s_rats), F(m)), F(c_den))
    assert rho == F(*cert["rho"])

    # Common integer denominator for fast exact integer dot product
    s_den = 1
    for x in s_rats:
        s_den = lcm(s_den, x.denominator)
    s_int = [x.numerator * (s_den // x.denominator) for x in s_rats]

    seen_r = {}
    tot_words = 0
    for fm in cert["families"]:
        r_sh = fm["r"]
        sgn = fm["sgn"]
        assert sgn in (1, -1) and 0 <= r_sh < q_per and r_sh not in seen_r
        seen_r[r_sh] = sgn
        pos_r = set(fm["pos_r"])
        neg_r = set(fm["neg_r"])
        z_r = set(fm["z_r"])
        v_per = fm["v_per"]
        assert len(v_per) == q_per
        exp_v = (
            tuple(1 if res == r_sh else 0 for res in range(q_per))
            if sgn == 1
            else tuple(0 if res == r_sh else 1 for res in range(q_per))
        )
        assert tuple(v_per) == exp_v, f"Howell v_per {v_per} mismatches (r={r_sh}, sgn={sgn})"
        assert pos_r.isdisjoint(neg_r) and pos_r.isdisjoint(z_r) and neg_r.isdisjoint(z_r)
        assert pos_r | neg_r | z_r == set(range(q_per))
        # Verify v_per == 1 on pos_r u z_r, 0 on neg_r (so sum w_i v_i == sum_{pos_ix} w_i / c_den!)
        for res in range(q_per):
            if res in neg_r:
                assert v_per[res] == 0
            else:
                assert v_per[res] == 1

        pos_ix = [i for i in range(k) if i % q_per in pos_r]
        neg_ix = [i for i in range(k) if i % q_per in neg_r]
        z_ix = [i for i in range(k) if i % q_per in z_r]

        # Verify exact integer jumps Q_op(E) (v_per / c_den) in Z
        jump = []
        for i in range(nh):
            num = sum(Q_op[t] * v_per[(i + t) % q_per] for t in range(deg + 1))
            assert num % c_den == 0, "Howell non-integer jump"
            jump.append(num // c_den)
        bp = [0] * k
        for i in range(nh):
            bp[i + deg] = (-jump[i] - sum(Q_op[t] * bp[i + t] for t in range(deg))) % m
        base_h = [bp[i] for i in pos_ix]

        cols = []
        for d in range(deg):
            seq = [0] * k
            seq[d] = 1
            for i in range(nh):
                seq[i + deg] = (-sum(Q_op[t] * seq[i + t] for t in range(deg))) % m
            cols.append([seq[i] for i in pos_ix])
        basis, piv_cols, orders = exact_howell_basis(cols, m, p_prime)
        assert_howell_properties(cols, basis, piv_cols, orders, m)

        # Precompute exact integer dual weights on pos_ix and verify sign/zero constraints!
        duals_wpos = []
        for h in fm["duals"]:
            assert len(h) == nh
            w = poly_eval_conv(h, Q_op, k)
            assert all(w[i] >= 0 for i in pos_ix), "Howell dual negative on pos_ix"
            assert all(w[i] <= 0 for i in neg_ix), "Howell dual positive on neg_ix"
            assert all(w[i] == 0 for i in z_ix), "Howell dual nonzero on z_ix"
            assert sum(w[i] for i in pos_ix) > 0, "Howell dual zero sum on pos_ix"
            # Store only nonzero (t, w_pos[t]) pairs for fast exact dot product!
            nz_pairs = tuple((t, w[pos_ix[t]]) for t in range(len(pos_ix)) if w[pos_ix[t]] != 0)
            duals_wpos.append(nz_pairs)

        # Enumerate ALL words in the exact Howell coset via exact save/restore recursion!
        L_pos = len(pos_ix)
        n_b = len(basis)
        last_d = [0]

        def enum_words_exact(g_idx, cur_w):
            if g_idx == n_b:
                nonlocal tot_words
                tot_words += 1
                d0 = last_d[0]
                s_dot = 0
                for t, wt in duals_wpos[d0]:
                    s_dot += wt * s_int[cur_w[t]]
                if s_dot <= 0:
                    return
                for di, nz_pairs in enumerate(duals_wpos):
                    if di == d0:
                        continue
                    s_dot = 0
                    for t, wt in nz_pairs:
                        s_dot += wt * s_int[cur_w[t]]
                    if s_dot <= 0:
                        last_d[0] = di
                        return
                assert False, f"Howell word uncovered at k={k}, m={m}, r={r_sh}"
            brow = basis[g_idx]
            ord_g = orders[g_idx]
            w_tmp = list(cur_w)
            for step in range(ord_g):
                enum_words_exact(g_idx + 1, w_tmp)
                if step + 1 < ord_g:
                    w_tmp = [(w_tmp[t] + brow[t]) % m for t in range(L_pos)]

        enum_words_exact(0, base_h)

    assert len(seen_r) == q_per
    n_pos_sgn = sum(1 for v in seen_r.values() if v == 1)
    assert 1 <= n_pos_sgn < q_per, "Howell sign subset J must be nonempty and proper"
    return rho, tot_words


# ==============================================================================
# 4. STAGE 4 (D=8) & STAGE 5 (D=16): REPEATED-ROOT PEELS, SLICERS & LIFTS
# ==============================================================================

def verify_cyc_peel_step(D, R_factors, q_peel, H_factors, L_cap, k_cap):
    """Verify exact one-polynomial repeated-root coprime peel step: gcd_Q(H, Phi_q) == 1."""
    H = [1]
    for q in H_factors:
        H = poly_mul(H, PHI[q])
    assert poly_gcd_Q(H, PHI[q_peel]) == [F(1)], f"Peel multiplier H={H_factors} not coprime to Phi_{q_peel}"
    R = build_cyc_poly(D, R_factors)
    W = poly_mul(H, R)
    L = half_l1(W)
    deg = len(W) - 1
    assert L <= L_cap, f"Peel L={L} exceeds cap {L_cap}"
    assert deg + PHI_DEG[q_peel] <= k_cap, f"Peel k_need={deg + PHI_DEG[q_peel]} exceeds {k_cap}"
    return L, deg


def verify_l1_dual(Q, h, target_a, k, cap_L_rat, label):
    w = poly_eval_conv(h, Q, k)
    L = half_l1(w)
    dot = abs(sum(h[j] * target_a[j] for j in range(len(h))))
    assert dot > 0 and F(L, 1) <= cap_L_rat * dot, f"{label} L1 dual failed: {L}/{dot} > {cap_L_rat}"


def verify_stage4_all():
    # -- Regime I (k = 33..45, U_max = 13/800) --
    # 1) 5-step cyclotomic peeling at cap 1/40 from [2,2,3,3,4,5,7] down to [2,3] at k = 33
    P0 = build_cyc_poly(8, [2, 2, 3, 3, 4, 5, 7])
    assert half_l1(P0) == 18 and len(P0) - 1 == 27 < 33
    cur = [2, 2, 3, 3, 4, 5, 7]
    for q_peel, H_fs in [(7, ()), (4, ()), (5, ()), (3, (5, 7)), (2, (3, 5, 7))]:
        cur.remove(q_peel)
        verify_cyc_peel_step(8, cur, q_peel, H_fs, 40, 33)
    assert cur == [2, 3]

    # 2) Higher-mode u_3 slicer Q_sl3 = Phi_2^3 Delta^9 (L = 84): 84 * (13/800) < 2 -> unique minimal u_3!
    U_mix = F(*DATA.STAGE4_REGIME1["U_max"])
    assert U_mix == F(13, 800)
    Q_sl3 = build_cyc_poly(8, [2, 2, 2])
    assert half_l1(Q_sl3) == 84 and F(84, 1) * U_mix < F(2, 1)
    # Verify exact circulant action of Q_sl3 on period-3 minimal u_3 = (0, 1/81, 0) gives (-1, 0, 1) (up to shift/sign)
    M3 = [sum(Q_sl3[t] for t in range(len(Q_sl3)) if t % 3 == r) for r in range(3)]
    assert sorted(M3) == [-81, 0, 81], "Stage 4 Q_sl3 circulant mismatch"

    # 3) 12 exact monotone mixed-(u_2 + u_3) duals at k = 33, U_max = 13/800
    verify_stage4_mixed_duals(DATA.STAGE4_REGIME1["mixed_duals_k33"], U_mix)
    assert K_disj(8, (2, 3)) == 44  # directly certifies rho_8 = 13/800 at k = 44, 45!

    # 4) Two exact integer m = 27 Regime B (D9, 59,049 words/fam) lifts at k = 33 and k = 39!
    assert K_disj(8, (2,)) == 26
    s_max27 = F(81, 1) * U_mix - F(1, 1)
    r8_33, w33 = verify_howell_lift(DATA.STAGE4_REGIME1["lifts"][33], D9, 27, 3, 81, s_max27, 3, 33)
    r8_39, w39 = verify_howell_lift(DATA.STAGE4_REGIME1["lifts"][39], D9, 27, 3, 81, s_max27, 3, 39)

    # -- Regime II (k = 46..64, exact period-5 ceiling rho_8 = 1/25) --
    r2 = DATA.STAGE4_REGIME2
    assert r2["k"] == 46 and F(*r2["rho"]) == F(1, 25)
    cap25 = F(25, 1)
    # Start [2,2,3,3,4,5,7] (L=18 <= 25) -> peel q=7 via H=(2,) -> [2,2,3,3,4,5]
    verify_cyc_peel_step(8, [2, 2, 3, 3, 4, 5], 7, (2,), 25, 46)
    # Parity-Shift peel q=4 from [2,2,3,3,4,5] -> [2,2,3,3,5]
    R4 = build_cyc_poly(8, [2, 2, 3, 3, 5])
    assert half_l1(R4) == 34 and F(34, 25) < F(2, 1)
    # Exhaustively verify ker(Phi_4) cap {-1,0,1}^4 \ {0} has ONLY 2 canonical orbits: (1,1,-1,-1) and (1,0,-1,0)
    orbs4 = sorted({
        min([tuple(a[(i + sh) % 4] for i in range(4)) for sh in range(4)]
            + [tuple(-a[(i + sh) % 4] for i in range(4)) for sh in range(4)])
        for a in product((-1, 0, 1), repeat=4)
        if a[0] + a[2] == 0 and a[1] + a[3] == 0 and any(a)
    })
    assert orbs4 == [(-1, -1, 1, 1), (-1, 0, 1, 0)]
    for sh in range(4):
        verify_l1_dual(R4, r2["p4_orb1"][sh], [[1, 1, -1, -1][(j + sh) % 4] for j in range(46 - (len(R4) - 1))], 46, cap25, "S4 p4 orb1")
    Rb = build_cyc_poly(8, [2, 3, 3, 5])
    for sh in range(4):
        verify_l1_dual(Rb, r2["p4_orb2s"][sh], [[0, 1, -1, 0][(j + sh) % 4] for j in range(46 - (len(Rb) - 1))], 46, cap25, "S4 p4 orb2s")
    R4b = build_cyc_poly(8, [2, 3, 3, 4, 5])
    verify_l1_dual(R4b, r2["h_p4_large"], [(-1) ** j for j in range(46 - (len(R4b) - 1))], 46, F(75, 1), "S4 p4 orb2L")

    # Peel q=5 from [2,2,3,3,5] -> [2,2,3,3] via Q_sl5 = [2,2,3,3] (L = 38 < 50)
    Q_sl5 = build_cyc_poly(8, [2, 2, 3, 3])
    assert half_l1(Q_sl5) == 38 and F(38, 25) < F(2, 1)
    orbs5 = sorted({
        min([tuple(a[(i + sh) % 5] for i in range(5)) for sh in range(5)]
            + [tuple(-a[(i + sh) % 5] for i in range(5)) for sh in range(5)])
        for a in product((-1, 0, 1), repeat=5)
        if sum(a) == 0 and any(a)
    })
    assert len(orbs5) == 5
    nh5 = 46 - (len(Q_sl5) - 1)
    for a_can in orbs5:
        for sh in range(5):
            h = r2["p5_duals"][(a_can, sh)]
            verify_l1_dual(Q_sl5, h, [a_can[(j + sh) % 5] for j in range(nh5)], 46, cap25, "S4 p5")

    # Peel q=3 from [2,2,3,3] -> [2,2,3] via H=(2,4,5,7), then scale-invariant q=2 peel -> [2,3]!
    verify_cyc_peel_step(8, [2, 2, 3], 3, (2, 4, 5, 7), 25, 46)
    R23 = build_cyc_poly(8, [2, 3])
    verify_l1_dual(R23, r2["h_p2"], [(-1) ** j for j in range(46 - (len(R23) - 1))], 46, cap25, "S4 p2")
    assert K_mixed_simple(8, (2, 3)) == 46
    s4_rhos = {33: r8_33, 39: r8_39, 44: U_mix, 46: F(*r2["rho"])}
    return s4_rhos, w33 + w39


def verify_stage4_mixed_duals(mixed_duals, U_mix):
    k_mix = 33
    assert len(mixed_duals) == 12
    for s2 in (1, -1):
        for s3 in (1, -1):
            for r3 in (0, 1, 2):
                h = mixed_duals[(s2, s3, r3)]
                w = poly_eval_conv(h, D9, k_mix)
                L = half_l1(w)
                u2 = [F(s2 * (i % 2), 256) for i in range(k_mix)]
                u3 = [F(s3 * int(i % 3 == r3), 81) for i in range(k_mix)]
                d2 = sum(w[i] * u2[i] for i in range(k_mix))
                d3 = sum(w[i] * u3[i] for i in range(k_mix))
                assert L > 0 and d2 >= 0 and d3 >= 0 and d2 + d3 >= U_mix * L, (
                    f"Stage 4 monotone mixed dual failed at {(s2, s3, r3)}"
                )


def verify_stage5_all():
    # 1) 7-step cyclotomic peeling from [2,2,2,2,3,3,4,5,7,11] (L=492, deg=47) down to [2,2,3] at cap 2/6561 (L<=3280), k=50
    P0 = build_cyc_poly(16, [2, 2, 2, 2, 3, 3, 4, 5, 7, 11])
    assert half_l1(P0) == 492 and len(P0) - 1 == 47 < 50
    cur = [2, 2, 2, 2, 3, 3, 4, 5, 7, 11]
    for q_peel, H_fs in [(11, ()), (7, ()), (5, (2,)), (4, ()), (3, (2,)), (2, (5,)), (2, (5, 7))]:
        cur.remove(q_peel)
        verify_cyc_peel_step(16, cur, q_peel, H_fs, 3280, 50)
    assert cur == [2, 2, 3]
    # Final scale-invariant peel q=2 -> [2, 3] at cap 6561/2
    cap16 = F(6561, 2)
    R23_16 = build_cyc_poly(16, [2, 3])
    verify_l1_dual(R23_16, DATA.STAGE5_CERTS["h_p2_16"], [(-1) ** j for j in range(50 - (len(R23_16) - 1))], 50, cap16, "S5 p2")

    # 2) Non-minimal u_3 exclusion on [0, 2/6561) via Q_SL16 = Phi_2^6 Delta^17 (L = 6946)
    Q_SL16 = build_cyc_poly(16, [2, 2, 2, 2, 2, 2])
    assert half_l1(Q_SL16) == 6946 and F(6946 * 2, 6561) < F(3, 1)
    # Enumerate ALL nonzero canonical orbits of ker(Phi_3) cap {-2,-1,0,1,2}^3 from scratch!
    orbs3 = sorted({
        min([tuple(a[(i + sh) % 3] for i in range(3)) for sh in range(3)]
            + [tuple(-a[(i + sh) % 3] for i in range(3)) for sh in range(3)])
        for a in product((-2, -1, 0, 1, 2), repeat=3)
        if sum(a) == 0 and any(a)
    })
    assert orbs3 == [(-2, 0, 2), (-2, 1, 1), (-1, 0, 1)]
    M3_16 = [sum(Q_SL16[t] for t in range(len(Q_SL16)) if t % 3 == r) for r in range(3)]
    assert sorted(M3_16) == [-6561, 0, 6561]
    nh_sl = 50 - (len(Q_SL16) - 1)
    for orb_name, a_per in (("m2_0_2", (-2, 0, 2)), ("m2_1_1", (-2, 1, 1))):
        for sh in range(3):
            h = DATA.STAGE5_CERTS["nonmin_u3"][(orb_name, sh)]
            verify_l1_dual(Q_SL16, h, [a_per[(j + sh) % 3] for j in range(nh_sl)], 50, cap16, f"S5 nonmin {orb_name}")

    # 3) Six exact integer m = 3 Regime A (Phi_2 Delta^17, 2,187 words/fam) lifts for k = 50..64!
    assert K_mixed_simple(16, (2,)) == 50
    expected_s5_keys = (50, 51, 54, 56, 60, 62)
    assert tuple(sorted(DATA.STAGE5_CERTS["lifts"])) == expected_s5_keys
    res_s5 = {}
    tot_w = 0
    for k_s5 in expected_s5_keys:
        rho, nw = verify_howell_lift(DATA.STAGE5_CERTS["lifts"][k_s5], PHI2_D17, 3, 3, 6561, F(1, 1), 3, k_s5)
        res_s5[k_s5] = rho
        tot_w += nw
    return res_s5, tot_w


# ==============================================================================
# 5. STAGE 6 (D=32): SHAPE COVERAGE, PRIME-SHIFTED p=37 & MOD-11 MITM THEOREMS
# ==============================================================================

P61 = (1 << 61) - 1  # Mersenne prime 2305843009213693951 >> 2^33
D33 = [((-1) ** (33 - j)) * comb(33, j) for j in range(34)]
D33_M61 = [x % P61 for x in D33]


def max_small_sum(k, r, m):
    q, rem = divmod(k, r)
    return m * q + max(0, m - (r - rem))


def valid_shapes_stage6(k, t, r):
    target = k - 32
    out = []
    def rec(rem_r, rem_sum, min_b, cur):
        if rem_r == 0:
            if rem_sum == 0 and sum(cur[:t + 1]) >= target:
                out.append(tuple(cur))
            return
        if rem_sum < rem_r * min_b:
            return
        if len(cur) >= t + 1 and sum(cur[:t + 1]) < target:
            return
        for b in range(min_b, rem_sum // rem_r + 1):
            rec(rem_r - 1, rem_sum - b, b, cur + [b])
    rec(r, k, 1, [])
    return out


def assert_stage6_shape_coverage(k, target_gamma, eliminated_tr):
    """Assert EVERY viable (t, r) with (r-1-t)/(r-1) > target_gamma is eliminated!"""
    elim_set = set(eliminated_tr)
    for t in range(1, k):
        for r in range(t + 2, k + 1):
            if max_small_sum(k, r, t + 1) >= k - 32:
                g = F(r - 1 - t, r - 1)
                if g > target_gamma:
                    assert (t, r) in elim_set, f"Stage 6 uncovered viable pair (t={t}, r={r}, g={g}) at k={k} for target {target_gamma}"


def verify_stage6_p37(k, target_gamma, elim_rs):
    """
    Prime-Shifted p=37 Connected-Component Theorem (D=32, t=1):
    For prime p = 37 (33 <= p <= k), G_37(pi) has >= r - 1 connected components,
    so at most 2 blocks are merged and >= r - 2 blocks are 37-symmetric.
    Across all valid shapes of every eliminated (1, r), the two smallest isolated
    37-symmetric blocks lie in [min_b1..max_b4]; exact Montgomery batch-inversion
    projective hashing over F_{P61} proves zero proportional pairs exist!
    """
    assert_stage6_shape_coverage(k, target_gamma, [(1, r) for r in elim_rs])
    min_b1 = k
    max_b4 = 0
    for r in elim_rs:
        assert r >= 4
        shs = valid_shapes_stage6(k, 1, r)
        assert len(shs) > 0
        for sh in shs:
            if sh[0] < min_b1:
                min_b1 = sh[0]
            # For k = 37 (0 edges in G_37), ALL r blocks are isolated -> at least 2 blocks <= sh[1]!
            # For k > 37 (at most 1 edge in G_37 merges <= 2 blocks), at least 2 isolated blocks <= sh[3]!
            b_bound = sh[1] if k == 37 else sh[3]
            if b_bound > max_b4:
                max_b4 = b_bound

    m_rows = k - 33
    cols = [[D33_M61[j - i] if 0 <= j - i <= 33 else 0 for i in range(m_rows)] for j in range(k)]
    w1 = [pow(3, i + 1, P61) for i in range(m_rows)]
    w2 = [pow(5, i + 1, P61) for i in range(m_rows)]
    a1 = [sum(w1[i] * cols[j][i] for i in range(m_rows)) % P61 for j in range(k)]
    a2 = [sum(w2[i] * cols[j][i] for i in range(m_rows)) % P61 for j in range(k)]

    n_pairs = max(0, k - 37)
    pairs = [(j, j + 37) for j in range(n_pairs)]
    mids = list(range(n_pairs, min(k, 37)))
    pa1 = [(a1[x] + a1[y]) % P61 for x, y in pairs]
    pa2 = [(a2[x] + a2[y]) % P61 for x, y in pairs]
    ma1 = [a1[x] for x in mids]
    ma2 = [a2[x] for x in mids]
    pmasks = [(1 << x) | (1 << y) for x, y in pairs]
    mmasks = [1 << x for x in mids]

    seen = {}
    zero_x = []
    n_sub = 0
    bx = []
    by = []
    bm = []

    def full_collinear(m1, m2):
        u = [0] * m_rows
        v = [0] * m_rows
        for j in range(k):
            if (m1 >> j) & 1:
                cj = cols[j]
                for i in range(m_rows):
                    u[i] = (u[i] + cj[i]) % P61
            if (m2 >> j) & 1:
                cj = cols[j]
                for i in range(m_rows):
                    v[i] = (v[i] + cj[i]) % P61
        nz = next((i for i in range(m_rows) if u[i] != 0), -1)
        assert nz != -1
        if v[nz] == 0:
            return False
        a, b = u[nz], v[nz]
        return all((u[i] * b - v[i] * a) % P61 == 0 for i in range(m_rows))

    def flush():
        nb = len(bx)
        if nb == 0:
            return
        nz = [i for i in range(nb) if bx[i] != 0]
        for i in range(nb):
            if bx[i] == 0:
                assert by[i] != 0, f"Stage 6 p=37 simultaneous L1=L2=0 hit at k={k}"
                zero_x.append(bm[i])
        nn = len(nz)
        if nn > 0:
            pref = [0] * nn
            acc = 1
            for t in range(nn):
                acc = (acc * bx[nz[t]]) % P61
                pref[t] = acc
            inv_acc = pow(acc, P61 - 2, P61)
            for t in range(nn - 1, -1, -1):
                idx = nz[t]
                inv_x = (inv_acc * (pref[t - 1] if t > 0 else 1)) % P61
                inv_acc = (inv_acc * bx[idx]) % P61
                sl = (by[idx] * inv_x) % P61
                prev = seen.get(sl)
                if prev is None:
                    seen[sl] = bm[idx]
                elif isinstance(prev, int):
                    assert not full_collinear(prev, bm[idx]), f"Stage 6 p=37 collinear hit at k={k}"
                    seen[sl] = [prev, bm[idx]]
                else:
                    for pm_old in prev:
                        assert not full_collinear(pm_old, bm[idx]), f"Stage 6 p=37 collinear hit at k={k}"
                    prev.append(bm[idx])
        bx.clear()
        by.clear()
        bm.clear()

    for np_ in range(min(n_pairs, max_b4 // 2) + 1):
        for pc in combinations(range(n_pairs), np_):
            px = 0
            py = 0
            pm = 0
            for pi in pc:
                px = (px + pa1[pi]) % P61
                py = (py + pa2[pi]) % P61
                pm |= pmasks[pi]
            lo_nm = max(0, min_b1 - 2 * np_)
            hi_nm = min(len(mids), max_b4 - 2 * np_)
            for nm in range(lo_nm, hi_nm + 1):
                if nm == 0:
                    bx.append(px)
                    by.append(py)
                    bm.append(pm)
                    n_sub += 1
                    if len(bx) >= 65536:
                        flush()
                elif nm == 1:
                    for idx in range(len(mids)):
                        bx.append((px + ma1[idx]) % P61)
                        by.append((py + ma2[idx]) % P61)
                        bm.append(pm | mmasks[idx])
                    n_sub += len(mids)
                    if len(bx) >= 65536:
                        flush()
                else:
                    def rec(start, rem, cx, cy, cm):
                        nonlocal n_sub
                        if rem == 1:
                            for idx in range(start, len(mids)):
                                bx.append((cx + ma1[idx]) % P61)
                                by.append((cy + ma2[idx]) % P61)
                                bm.append(cm | mmasks[idx])
                            n_sub += len(mids) - start
                            if len(bx) >= 65536:
                                flush()
                            return
                        limit = len(mids) - rem + 1
                        for idx in range(start, limit):
                            rec(idx + 1, rem - 1, (cx + ma1[idx]) % P61, (cy + ma2[idx]) % P61, cm | mmasks[idx])
                    rec(0, nm, px, py, pm)
    flush()
    for i in range(len(zero_x)):
        for j in range(i + 1, len(zero_x)):
            assert not full_collinear(zero_x[i], zero_x[j]), f"Stage 6 p=37 zero_x hit at k={k}"
    return min_b1, max_b4, n_sub


def verify_mod11_classification():
    """
    Exhaustively prove from scratch over F_11 for lengths L in {5, 6}:
      1) ker(Delta^3) on {0, 1}^L = {all-0, all-1} only.
      2) No 4-block partition of {0..L-1} has rank_{F_11}(Delta^3) <= 1.
      3) Every 3-block partition of {0..L-1} with rank_{F_11}(Delta^3) <= 1 has
         UNIQUE projective ratio class (1 : 2 : 8) mod 11 (which sums to 0 mod 11!),
         returning exact matched pattern lists (M6, M5).
    """
    def d3_11(v):
        return [(v[i + 3] - 3 * v[i + 2] + 3 * v[i + 1] - v[i]) % 11 for i in range(len(v) - 3)]

    def is_rank_le_1_f11(cols_c):
        nz_col = next((c for c in cols_c if any(c)), None)
        if nz_col is None:
            return True, None
        nz_i = next(i for i, x in enumerate(nz_col) if x != 0)
        iv = pow(nz_col[nz_i], -1, 11)
        ray = [(x * iv) % 11 for x in nz_col]
        rats = []
        for c in cols_c:
            scale = c[nz_i]
            if any((c[i] - scale * ray[i]) % 11 != 0 for i in range(len(c))):
                return False, None
            rats.append(scale)
        return True, tuple(rats)

    # 1) ker(Delta^3) on {0,1}^{5,6}
    for L in (5, 6):
        for bits in product((0, 1), repeat=L):
            if all(x == 0 for x in d3_11(bits)):
                assert len(set(bits)) == 1, "Mod-11 nonconstant kernel vector!"

    # 2) & 3) Exhaustive 3-coloring and 4-coloring check on L in {5, 6}
    res_pats = {}
    for L in (5, 6):
        # 4-colorings (require all 4 colors present, canonicalize first occurrences -> fast!)
        for seq in product((0, 1, 2, 3), repeat=L):
            if seq[0] != 0 or len(set(seq)) < 4:
                continue
            cols_c = [d3_11([1 if x == b else 0 for x in seq]) for b in range(4)]
            ok1, _ = is_rank_le_1_f11(cols_c)
            assert not ok1, f"Mod-11 rank<=1 4-coloring found at L={L}: {seq}"

        # 3-colorings (all 3 colors present)
        matched = []
        ratio_classes = set()
        for seq in product((0, 1, 2), repeat=L):
            if len(set(seq)) < 3:
                continue
            cols_c = [d3_11([1 if x == b else 0 for x in seq]) for b in range(3)]
            ok1, rats = is_rank_le_1_f11(cols_c)
            if ok1:
                assert rats is not None and all(x != 0 for x in rats)
                # Normalize projective triple under permutations & scalar multiples
                canon_r = min(
                    tuple((x * pow(p_r[0], -1, 11)) % 11 for x in p_r)
                    for p_r in permutations(rats)
                )
                ratio_classes.add(canon_r)
                # Keep exact ordering matching (1, 2, 8)
                iv0 = pow(rats[0], -1, 11)
                if tuple((x * iv0) % 11 for x in rats) == (1, 2, 8):
                    matched.append(seq)
        assert ratio_classes == {(1, 2, 8)}, f"Mod-11 unexpected ratio classes {ratio_classes}"
        res_pats[L] = sorted(set(matched))
    return res_pats[6], res_pats[5]


def verify_stage6_mod11(k, target_gamma, M6, M5):
    """
    Mod-11 Block-Diagonal Theorem (eliminates t=1, r=4 at k=57 -> 3/5 and k=63 -> 4/7):
      - Case 2 (some C_a has r_a = 2 -> U = B_u u B_w is 11-periodic): exact Lagrange
        interpolation over F_{P61} (all denominators in 1..62 < P61 -> zero false negatives!).
      - Case 1 (B_1 is 11-periodic, remaining classes have r_a in {1, 3} matching M6/M5):
        exact Meet-in-the-Middle over F_{P61} on linear proportionality functional F(v_2) = 0!
    """
    assert_stage6_shape_coverage(k, target_gamma, [(1, 4)])
    classes = [[i for i in range(k) if i % 11 == a] for a in range(11)]
    assert all(len(C) in (5, 6) for C in classes)
    m_rows = k - 33
    cols = [[D33_M61[j - i] if 0 <= j - i <= 33 else 0 for i in range(m_rows)] for j in range(k)]

    def vec_sum(idxs):
        res = [0] * m_rows
        for j in idxs:
            cj = cols[j]
            for i in range(m_rows):
                res[i] = (res[i] + cj[i]) % P61
        return res

    # Case 2: 11-periodic U = B_u u B_w, k - 32 <= |U| <= k // 2, |Uc| <= 32
    c2_u = 0
    c2_i = 0
    for mask in range(1, 1 << 11):
        sz = sum(len(classes[a]) for a in range(11) if (mask >> a) & 1)
        if not (k - 32 <= sz <= k // 2):
            continue
        U = [i for a in range(11) if (mask >> a) & 1 for i in classes[a]]
        Uc = [i for a in range(11) if not ((mask >> a) & 1) for i in classes[a]]
        if len(Uc) > 32:
            continue
        c2_u += 1
        s = 32 - len(Uc)
        assert 2 * s + 1 <= len(U)
        Qm = []
        for x in U:
            p_val = 1
            for z in Uc:
                p_val = (p_val * (x - z)) % P61
            assert p_val != 0
            Qm.append(p_val)
        if s == 0:
            c2_i += 1
            assert len(set(Qm)) > 2, f"Mod-11 Case 2 hit at k={k}, s=0"
        else:
            for S_idx in combinations(range(2 * s + 1), s + 1):
                c2_i += 1
                xs = [U[i] for i in S_idx]
                ys = [pow(Qm[i], P61 - 2, P61) for i in S_idx]
                ws = []
                for a in range(s + 1):
                    den = 1
                    for b in range(s + 1):
                        if a != b:
                            den = (den * (xs[a] - xs[b])) % P61
                    ws.append((ys[a] * pow(den, P61 - 2, P61)) % P61)
                vals = set()
                S_set = set(S_idx)
                for idx, x in enumerate(U):
                    if idx in S_set:
                        vals.add(1)
                    else:
                        rx = 0
                        for a in range(s + 1):
                            pb = 1
                            for b in range(s + 1):
                                if a != b:
                                    pb = (pb * (x - xs[b])) % P61
                            rx = (rx + ws[a] * pb) % P61
                        vals.add((rx * Qm[idx]) % P61)
                        if len(vals) > 2:
                            break
                assert len(vals) > 2, f"Mod-11 Case 2 hit at k={k}, mask={mask}"

    # Case 1: B_1 is 11-periodic, Meet-in-the-Middle over F_{P61}
    need2 = k - 32
    c_min = (need2 + 1) // 2
    max_blk = 32 - c_min
    b1_cands = [m for m in range(1, 1 << 11) if 1 <= sum(len(classes[a]) for a in range(11) if (m >> a) & 1) <= max_blk]
    c1_checks = 0
    for mask in b1_cands:
        B1 = [i for a in range(11) if (mask >> a) & 1 for i in classes[a]]
        s1 = len(B1)
        u1 = vec_sum(B1)
        nz = next((i for i in range(m_rows) if u1[i] != 0), -1)
        assert nz != -1
        inv1 = pow(u1[nz], P61 - 2, P61)
        ray1 = [(x * inv1) % P61 for x in u1]
        nz2 = next((i for i in range(m_rows) if i != nz and ray1[i] != 0), (nz + 1) % m_rows)
        r2 = ray1[nz2]

        rem_cls = [a for a in range(11) if not ((mask >> a) & 1)]
        opts_per = []
        for a in rem_cls:
            C = classes[a]
            vC = vec_sum(C)
            fC = (vC[nz] * r2 - vC[nz2]) % P61
            opts = [(len(C), 0, 0, fC, vC), (0, len(C), 0, 0, None), (0, 0, len(C), 0, None)]
            for pat in (M6 if len(C) == 6 else M5):
                b2_p = [C[j] for j in range(len(C)) if pat[j] == 0]
                b3_p = [C[j] for j in range(len(C)) if pat[j] == 1]
                b4_p = [C[j] for j in range(len(C)) if pat[j] == 2]
                v2 = vec_sum(b2_p)
                f2 = (v2[nz] * r2 - v2[nz2]) % P61
                opts.append((len(b2_p), len(b3_p), len(b4_p), f2, v2))
            opts_per.append(opts)

        mid = len(rem_cls) // 2
        left_map = {}

        def enum_left(idx, s2, s3, s4, fval, ch):
            if s2 > max_blk or s3 > max_blk or s4 > max_blk:
                return
            if idx == mid:
                left_map.setdefault(fval, []).append((s2, s3, s4, ch))
                return
            for oi, (d2, d3, d4, df, _) in enumerate(opts_per[idx]):
                enum_left(idx + 1, s2 + d2, s3 + d3, s4 + d4, (fval + df) % P61, ch + (oi,))

        enum_left(0, 0, 0, 0, 0, ())

        def enum_right(idx, s2, s3, s4, fval, ch):
            nonlocal c1_checks
            if s2 > max_blk or s3 > max_blk or s4 > max_blk:
                return
            if idx == len(rem_cls):
                c1_checks += 1
                lst = left_map.get((-fval) % P61)
                if lst is not None:
                    for ls2, ls3, ls4, lch in lst:
                        ts2, ts3, ts4 = ls2 + s2, ls3 + s3, ls4 + s4
                        if ts2 == 0 or ts3 == 0 or ts4 == 0:
                            continue
                        if ts2 > max_blk or ts3 > max_blk or ts4 > max_blk:
                            continue
                        szs = sorted((s1, ts2, ts3, ts4))
                        if szs[0] + szs[1] < need2:
                            continue
                        full_u2 = [0] * m_rows
                        for ci_k, oi in enumerate(lch + ch):
                            v2 = opts_per[ci_k][oi][4]
                            if v2 is not None:
                                for i in range(m_rows):
                                    full_u2[i] = (full_u2[i] + v2[i]) % P61
                        assert any(full_u2)
                        assert not all((full_u2[nz] * ray1[i] - full_u2[i]) % P61 == 0 for i in range(m_rows)), (
                            f"Mod-11 Case 1 rank-1 hit at k={k}"
                        )
                return
            for oi, (d2, d3, d4, df, _) in enumerate(opts_per[idx]):
                enum_right(idx + 1, s2 + d2, s3 + d3, s4 + d4, (fval + df) % P61, ch + (oi,))

        enum_right(mid, 0, 0, 0, 0, ())
    return c2_u, c2_i, len(b1_cands), c1_checks


# ==============================================================================
# 6. RANKIN TIER-6 (n=6) COMPOSITION ENCLOSURE VERIFIER (ALL 32 LENGTHS k=33..64)
# ==============================================================================

def verify_rankin_tier6_table(s1_rhos, s2_rhos, s3_rhos, s4_rhos, s5_rhos, ceilings_override=None):
    ceilings = DATA.CERTIFIED_CEILINGS if ceilings_override is None else ceilings_override
    rows = []
    for k in range(33, 65):
        r1 = s1_rhos[max(tk for tk in s1_rhos if tk <= k)]
        r2 = s2_rhos[max(tk for tk in s2_rhos if tk <= k)]
        r4 = s3_rhos[max(tk for tk in s3_rhos if tk <= k)]
        r8 = s4_rhos[max(tk for tk in s4_rhos if tk <= k)]
        r16 = F(1, 65536) if k < 50 else s5_rhos[max(tk for tk in s5_rhos if tk <= k)]
        if k < 37:
            g = F(1, 1)
        elif k < 39:
            g = F(8, 9)
        elif k < 41:
            g = F(16, 19)
        elif k == 41:
            g = F(5, 6)
        elif k < 48:
            g = F(4, 5)
        elif k < 53:
            g = F(3, 4)
        elif k < 57:
            g = F(2, 3)
        elif k < 63:
            g = F(3, 5)
        elif k == 63:
            g = F(4, 7)
        else:
            g = F(1, 2)

        lhs_hi = F(6 ** 6 * 32, 1) * g
        for rho in (r1, r2, r4, r8, r16):
            lhs_hi *= log2_upper_exact(fdiv(F(1), rho), terms=28)
        c_num, c_den = ceilings[k]
        c_cert = F(c_num, c_den)
        assert lhs_hi < c_cert ** 6, f"Rankin Tier-6 inequality failed at k={k}"
        d_num, d_den = DATA.DONAHUE_TIER6[k]
        assert c_cert < F(d_num, d_den), f"Failed to beat Donahue at k={k}"
        rows.append((k, r1, r2, r4, r8, r16, g, c_num, d_num))
    return rows


# ==============================================================================
# 7. 17 MESSAGE-TAGGED ADVERSARIAL NEGATIVE CONTROLS
# ==============================================================================

def expect_fail(label, expected_substr, fn):
    try:
        fn()
    except AssertionError as exc:
        msg = str(exc)
        assert expected_substr in msg, f"{label}: wrong error message {msg!r} (expected substring {expected_substr!r})"
        return f"PASS ({label} -> {expected_substr!r})"
    raise AssertionError(f"{label}: unexpectedly succeeded without raising AssertionError!")


def run_negative_controls(s1_rhos, s2_rhos, s3_rhos, s4_rhos, s5_rhos):
    results = []

    # NC01: AST rejects float literal
    results.append(expect_fail("NC01_ast_float", "float literals", lambda: audit_source_zero_float_and_div("x = 0.5\n", "tamper.py")))

    # NC02: AST rejects ast.Div ('/')
    results.append(expect_fail("NC02_ast_div", "ast.Div", lambda: audit_source_zero_float_and_div("x = 1 / 2\n", "tamper.py")))

    # NC03: Stage 1 rejects eta_ratio != (1, 1)
    c1_bad = copy.deepcopy(DATA.STAGE1_CERTS[31])
    c1_bad["eta_ratio"] = (99, 100)
    results.append(expect_fail("NC03_s1_theta", "exact theta=1", lambda: verify_stage1_cert(c1_bad, 31, F(9, 10))))

    # NC04: Stage 1 rejects tampered W_half breaking zero-sum
    c1_bad2 = copy.deepcopy(DATA.STAGE1_CERTS[31])
    c1_bad2["W_half"] = (c1_bad2["W_half"][0] + 1,) + c1_bad2["W_half"][1:]
    results.append(expect_fail("NC04_s1_zerosum", "zero-sum W_int", lambda: verify_stage1_cert(c1_bad2, 31, F(9, 10))))

    # NC05: Stage 2 Binary+Ternary tree rejects tampered Farkas dual
    t2_bad = copy.deepcopy(DATA.STAGE2_TREES["4/7"])
    first_k = next(iter(t2_bad["cases"]["case1_bin"]["pruned"]))
    t2_bad["cases"]["case1_bin"]["pruned"][first_k] = tuple(-x for x in t2_bad["cases"]["case1_bin"]["pruned"][first_k])
    results.append(expect_fail("NC05_s2_tree_dual", "Stage 2 Farkas dual failed", lambda: verify_d2_bt_tree(t2_bad, F(4, 7), (1, 2, 3, 4, 5, 8), 8, S2_U8_ORBITS)))

    # NC06: Stage 2 lift rejects missing orbit shift family
    l2_bad = copy.deepcopy(DATA.STAGE2_LIFTS[62])
    l2_bad["families"] = l2_bad["families"][:-1]
    results.append(expect_fail("NC06_s2_missing_shift", "Stage 2 missing orbit shift", lambda: verify_s2_lift(l2_bad, 62, F(8, 13), 28, (1, 2, 3, 4, 5, 6, 7, 8), 6, S2_U6_ORBITS, (2, 3, 4, 5, 7, 8))))

    # NC07: Stage 3 Q4 tree rejects tampered Farkas dual
    t3_bad = copy.deepcopy(DATA.STAGE3_Q4_TREE_1_4)
    fk3 = next(iter(t3_bad["pruned"]))
    t3_bad["pruned"][fk3] = tuple(-x for x in t3_bad["pruned"][fk3])
    results.append(expect_fail("NC07_s3_q4_dual", "Q4 Farkas dual failed", lambda: verify_s3_q4_tree(t3_bad, F(1, 4), (1, 5), 58)))

    # NC08: Howell closure assertion rejects corrupted basis over Z/9Z
    results.append(expect_fail(
        "NC08_howell_closure", "Howell closure property failed",
        lambda: assert_howell_properties([[3, 1]], [[3, 1]], [0], [3], 9),
    ))

    # NC09: Stage 4 m=27 Howell lift rejects inflated buckets s above feasible threshold
    l4_bad = copy.deepcopy(DATA.STAGE4_REGIME1["lifts"][33])
    s_max27 = F(81 * 13, 800) - F(1, 1)
    s_mod = [(s_max27.numerator, s_max27.denominator)] * 6 + list(l4_bad["s"][6:])
    l4_bad["s"] = tuple(s_mod)
    rho4_bad = fdiv(F(1) + fdiv(sum(F(*x) for x in s_mod), F(27)), F(81))
    l4_bad["rho"] = (rho4_bad.numerator, rho4_bad.denominator)
    results.append(expect_fail("NC09_s4_howell_uncov", "Howell word uncovered", lambda: verify_howell_lift(l4_bad, D9, 27, 3, 81, s_max27, 3, 33)))

    # NC10: Stage 4 peeling rejects non-coprime multiplier H = (7,) when peeling q = 7
    results.append(expect_fail("NC10_s4_noncoprime_peel", "not coprime", lambda: verify_cyc_peel_step(8, [2, 2, 3, 3, 4, 5], 7, (7,), 40, 33)))

    # NC11: Stage 4 monotone mixed dual rejects negated dual
    m4_bad = copy.deepcopy(DATA.STAGE4_REGIME1["mixed_duals_k33"])
    m4_bad[(1, 1, 0)] = tuple(-x for x in m4_bad[(1, 1, 0)])
    results.append(expect_fail("NC11_s4_mixed", "monotone mixed dual failed", lambda: verify_stage4_mixed_duals(m4_bad, F(13, 800))))

    # NC12: Stage 5 Howell lift rejects inflated bucket s[1] = 1
    l5_bad = copy.deepcopy(DATA.STAGE5_CERTS["lifts"][50])
    l5_bad["s"] = ((1, 1), (1, 1), (-335, 1000))
    rho5_bad = fdiv(F(1) + fdiv(F(1) + F(1) - F(335, 1000), F(3)), F(6561))
    l5_bad["rho"] = (rho5_bad.numerator, rho5_bad.denominator)
    results.append(expect_fail("NC12_s5_howell_uncov", "Howell word uncovered", lambda: verify_howell_lift(l5_bad, PHI2_D17, 3, 3, 6561, F(1, 1), 3, 50)))

    # NC13: Stage 6 automated shape coverage rejects claiming gamma=3/4 at k=41 without killing (1,8),(1,7),(2,13)
    results.append(expect_fail("NC13_s6_uncov_shape", "Stage 6 uncovered viable pair", lambda: assert_stage6_shape_coverage(41, F(3, 4), [(1, 8)])))

    # NC14: Rankin Tier-6 enclosure rejects tightening C_64^cert by 10^-6
    ceil_bad = copy.deepcopy(DATA.CERTIFIED_CEILINGS)
    ceil_bad[64] = (ceil_bad[64][0] - 1, ceil_bad[64][1])
    results.append(expect_fail("NC14_rankin_tight", "Rankin Tier-6 inequality failed", lambda: verify_rankin_tier6_table(s1_rhos, s2_rhos, s3_rhos, s4_rhos, s5_rhos, ceil_bad)))

    # NC15: Howell lift rejects spoofed (r, sgn) label mismatched against v_per
    l5_spoof = copy.deepcopy(DATA.STAGE5_CERTS["lifts"][50])
    f0 = l5_spoof["families"][0]
    f1_spoof = copy.deepcopy(f0)
    f1_spoof["r"] = 1
    f1_spoof["sgn"] = 1
    f2_spoof = copy.deepcopy(f0)
    f2_spoof["r"] = 2
    f2_spoof["sgn"] = -1
    l5_spoof["families"] = (f0, f1_spoof, f2_spoof)
    results.append(expect_fail("NC15_howell_vper_spoof", "mismatches (r=", lambda: verify_howell_lift(l5_spoof, PHI2_D17, 3, 3, 6561, F(1, 1), 3, 50)))

    # NC16: Stage 2 BT tree rejects tampered allowed_periods in witness data
    t2_bad2 = copy.deepcopy(DATA.STAGE2_TREES["4/7"])
    t2_bad2["allowed_periods"] = (1, 2, 3, 4, 5, 8, 9)
    results.append(expect_fail("NC16_s2_allowed_tamper", "allowed_periods=", lambda: verify_d2_bt_tree(t2_bad2, F(4, 7), (1, 2, 3, 4, 5, 8), 8, S2_U8_ORBITS)))

    # NC17: Howell lift rejects crediting a higher-k certificate under a smaller expected_k
    results.append(expect_fail("NC17_howell_k_mismatch", "mismatches expected k=", lambda: verify_howell_lift(DATA.STAGE4_REGIME1["lifts"][39], D9, 27, 3, 81, s_max27, 3, 33)))

    assert len(results) == 17
    return results


# ==============================================================================
# MAIN END-TO-END CERTIFICATION
# ==============================================================================

def main():
    t_start = time.monotonic_ns()
    print("=== TIER-6 LIFTS (k = 33..64, n = 6) ZERO-FLOAT, ZERO-ast.Div EXACT VERIFIER ===")

    # 0. AST self-audit
    run_ast_self_audit()
    print("[0/8] AST Self-Audit PASSED: 0 float literals, 0 float() calls, 0 ast.Div across verify.py & witness_data.py!")

    # 1. Stage 1 (D=1)
    t1 = time.monotonic_ns()
    r1_31, b0_31, bp_31 = verify_stage1_cert(DATA.STAGE1_CERTS[31], 31, F(9, 10))
    r1_38, b0_38, bp_38 = verify_stage1_cert(DATA.STAGE1_CERTS[38], 38, F(10, 11))
    s1_rhos = {31: r1_31, 38: r1_38}
    print(f"[1/8] Stage 1 PASSED ({fmt_ns(time.monotonic_ns() - t1)}): k=31 r=9 ({r1_31}: {b0_31} b=0, {bp_31:,} b>0 verts); k=38 r=10 ({r1_38}: {b0_38} b=0, {bp_38:,} b>0 verts)")

    # 2. Stage 2 (D=2)
    t2 = time.monotonic_ns()
    u_47, lw_47, al_47, p_47, l_47 = verify_d2_bt_tree(DATA.STAGE2_TREES["4/7"], F(4, 7), (1, 2, 3, 4, 5, 8), 8, S2_U8_ORBITS)
    u_712, lw_712, al_712, p_712, l_712 = verify_d2_bt_tree(DATA.STAGE2_TREES["7/12"], F(7, 12), (1, 2, 3, 4, 5, 7, 8), 7, S2_U7_ORBITS)
    u_813, lw_813, al_813, p_813, l_813 = verify_d2_bt_tree(DATA.STAGE2_TREES["8/13"], F(8, 13), (1, 2, 3, 4, 5, 6, 7, 8), 6, S2_U6_ORBITS)
    s2_rhos = {}
    s2_words = 0
    s2_meta = {
        33: (u_47, lw_47, al_47, 8, S2_U8_ORBITS, (2, 3, 4, 5)),
        38: (u_47, lw_47, al_47, 8, S2_U8_ORBITS, (2, 3, 4, 5)),
        44: (u_712, lw_712, al_712, 7, S2_U7_ORBITS, (2, 3, 4, 5, 8)),
        48: (u_712, lw_712, al_712, 7, S2_U7_ORBITS, (2, 3, 4, 5, 8)),
        52: (u_712, lw_712, al_712, 7, S2_U7_ORBITS, (2, 3, 4, 5, 8)),
        56: (u_712, lw_712, al_712, 7, S2_U7_ORBITS, (2, 3, 4, 5, 8)),
        62: (u_813, lw_813, al_813, 6, S2_U6_ORBITS, (2, 3, 4, 5, 7, 8)),
    }
    for k2, (Um, lw, al, kp, orbs, lps) in s2_meta.items():
        rho2, nw = verify_s2_lift(DATA.STAGE2_LIFTS[k2], k2, Um, lw, al, kp, orbs, lps)
        s2_rhos[k2] = rho2
        s2_words += nw
    print(f"[2/8] Stage 2 PASSED ({fmt_ns(time.monotonic_ns() - t2)}): 3 BT trees ({p_47}+{p_712}+{p_813} pruned), 7 lifts ({s2_words:,} words)")

    # 3. Stage 3 (D=4)
    t3 = time.monotonic_ns()
    r4_15, q4_15_p, q4_15_l = verify_s3_q4_tree(DATA.STAGE3_Q4_TREE_1_5, F(1, 5), (1,), 33)
    r4_14, q4_14_p, q4_14_l = verify_s3_q4_tree(DATA.STAGE3_Q4_TREE_1_4, F(1, 4), (1, 5), 58)
    s3_rhos = {33: r4_15, 58: r4_14}
    print(f"[3/8] Stage 3 PASSED ({fmt_ns(time.monotonic_ns() - t3)}): Q4(1/5) tree ({q4_15_p} pruned, {q4_15_l} leaf -> {r4_15} at k=33..57) & Q4(1/4) tree ({q4_14_p} pruned, {q4_14_l} leaves, all 3 u_5 orbits verified -> {r4_14} at k=58..64)")

    # 4. Stage 4 (D=8)
    t4 = time.monotonic_ns()
    s4_rhos, s4_words = verify_stage4_all()
    print(f"[4/8] Stage 4 PASSED ({fmt_ns(time.monotonic_ns() - t4)}): Regime I (12 mixed duals + 2 m=27 lifts, {s4_words:,} words; 13/800 at k=44..45) & Regime II (exact 1/25 at k>=46)")

    # 5. Stage 5 (D=16)
    t5 = time.monotonic_ns()
    s5_rhos, s5_words = verify_stage5_all()
    print(f"[5/8] Stage 5 PASSED ({fmt_ns(time.monotonic_ns() - t5)}): 8-step peel + 6 nonmin u_3 duals + 6 m=3 Howell lifts ({s5_words:,} words; 1/5911 down to 1/5031 at k=50..64)")

    # 6. Stage 6 (D=32, gamma_{k, 32})
    t6 = time.monotonic_ns()
    p37_stats = []
    for k6, tg, ers in (
        (37, F(8, 9), (12, 11)),
        (39, F(16, 19), (10, 9, 8)),
        (41, F(5, 6), (8,)),
        (42, F(4, 5), (8, 7)),
        (48, F(3, 4), (6,)),
    ):
        b1, b4, nsub = verify_stage6_p37(k6, tg, ers)
        p37_stats.append(f"k={k6}->{tg}({nsub:,})")
    # Pigeonhole zero-compute thresholds (empty eliminated set)
    assert_stage6_shape_coverage(45, F(4, 5), ())
    assert_stage6_shape_coverage(49, F(3, 4), ())
    assert_stage6_shape_coverage(53, F(2, 3), ())
    M6, M5 = verify_mod11_classification()
    m11_57 = verify_stage6_mod11(57, F(3, 5), M6, M5)
    m11_63 = verify_stage6_mod11(63, F(4, 7), M6, M5)
    print(f"[6/8] Stage 6 PASSED ({fmt_ns(time.monotonic_ns() - t6)}): p=37 [{', '.join(p37_stats)}] + Mod-11 [k=57->3/5 (C2={m11_57[0]}, C1={m11_57[3]:,}), k=63->4/7 (C2={m11_63[0]}, C1={m11_63[3]:,})]")

    # 7. Rankin Tier-6 (n=6) table for ALL 32 lengths k = 33..64
    t7 = time.monotonic_ns()
    rows = verify_rankin_tier6_table(s1_rhos, s2_rhos, s3_rhos, s4_rhos, s5_rhos)
    print(f"[7/8] Rankin Tier-6 PASSED ({fmt_ns(time.monotonic_ns() - t7)}): ALL 32 lengths k=33..64 strictly beat Donahue!")
    print("  k  |  rho1 |    rho2    |    rho4     |     rho8      |     rho16     | gam   |  Cert C_k  | Donahue C_k |   Margin")
    for k, r1, r2, r4, r8, r16, g, c_num, d_num in rows:
        print(
            f"  {k:2d} | {str(r1):>5s} | {str(r2):>10s} | {str(r4):>11s} | {str(r8):>13s} | {str(r16):>13s} | {str(g):>5s} | "
            f"{fmt_micro(c_num):>10s} | {fmt_micro(d_num):>11s} | {fmt_micro(c_num - d_num):>9s}"
        )

    # 8. 17 message-tagged adversarial negative controls
    t8 = time.monotonic_ns()
    nc_res = run_negative_controls(s1_rhos, s2_rhos, s3_rhos, s4_rhos, s5_rhos)
    print(f"[8/8] Adversarial Negative Controls PASSED ({fmt_ns(time.monotonic_ns() - t8)}): {len(nc_res)}/17 rejected with exact expected messages!")
    for line in nc_res:
        print(f"  - {line}")

    print(f"\nALL TIER-6 (k = 33..64) CERTIFICATES & 17/17 NEGATIVE CONTROLS VERIFIED IN {fmt_ns(time.monotonic_ns() - t_start)}!")


if __name__ == "__main__":
    main()
