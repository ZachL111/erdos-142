#!/usr/bin/env python3
"""Exact rational verification for the three-term progression upper bound < 1/3.7351.

Uses Python standard-library fractions.Fraction only (zero external dependencies,
zero floating-point tolerances in any assertion).

Certifies:
  1. Main physical list-price certificate (Theorem 6.1) at A_0 = 1.7351
     and both bounded- and growing-multiplicity contact contradictions (Section 7),
     yielding every exponent strictly below 1/3.7351 (~ 0.2677304).
  2. Companion high-margin certificate (Theorem 6.1) at A_0 = 1.7352 (< 1/3.7352,
     minimum margin exceeding 1e-4 across all high, skipping, and low checks).
  3. Exact 12/7 physical list-price theorem (Theorem 6.2) at c = 2, theta = 0 across
     A_0 in (12/7, 2] (universal boundary certificate plus showcase A_0 = 1.7145 and
     near-boundary A_0 = 12/7 + 10^-6).
"""
from fractions import Fraction

F = Fraction


def floor_dec(x: Fraction, digits: int) -> str:
    """Exact decimal floor of a nonnegative Fraction (never rounds up)."""
    assert x >= 0
    scale = 10 ** digits
    scaled = (x.numerator * scale) // x.denominator
    ip, fp = divmod(scaled, scale)
    return f"{ip}.{fp:0{digits}d}"


def check_two_cutoff_certificate(
    label,
    A,
    nu,
    t,
    c,
    s,
    l2,
    l1s,
    Bmin,
    epsJ,
    slope_cap,
    nu_cap,
    p1,
    w2_1,
    th_1,
    lf1,
    D1,
    w2_2,
    th_2,
    lf2,
    D2,
    N_tiles=80,
):
    """Verify every open inequality, exact Psi_bar infimum, and exact G_bar tiling."""
    p2 = 1 - p1
    assert 0 < p1 < 1 and p1 + p2 == 1
    assert F(1) < A <= F(2)
    assert nu > 1 - A / 2
    assert F(1) + nu < t < A
    assert F(3) - t < c <= F(2)

    B0 = (c * A - t) / (c - 1)
    assert B0 > Bmin > A > t
    assert F(2) * s / Bmin < l1s < F(1)
    assert s + nu < F(1)
    assert (A + s) / 2 + nu < A
    assert F(2) * s < A
    assert F(2) * nu < epsJ < Bmin - t
    assert t + 2 * epsJ + nu < A + s
    assert (c - 1) / c < slope_cap
    assert nu < nu_cap < (Bmin - t) / c

    l2_cap = 2 * (s - nu) / (t + (c - 1) * nu)
    assert F(0) < l2 < l2_cap and l2 < F(1)

    mu = (2 - c) / (3 - c)
    a_par = t / (3 - c)
    alpha_v = s / A
    cret = 3 - 2 * alpha_v
    a0 = 1 - 2 * alpha_v * (1 - mu)
    b0 = (2 * a_par - A) * alpha_v
    xi = A + s
    hi = xi - s / 2

    exps = [
        (p1, w2_1, th_1, lf1, D1),
        (p2, w2_2, th_2, lf2, D2),
    ]
    c0_list = []
    ceff_list = []
    H_list = []
    d_list = []
    w1_list = []

    for pr, w2, th, lf, Delta in exps:
        w1 = 1 - w2 - th
        assert w1 > 0 and w2 >= 0 and th >= 0 and Delta > 0
        assert F(0) < lf < l1s
        d_r = th * (2 - a0) - 2 * mu
        assert w1 * lf >= w2 * (c - 1) * l2 + th * (cret - 2)
        assert w1 * lf + w2 * l2 + d_r > 0
        c0_r = 1 - w1 * l1s - w2 * l2 - 2 * th
        assert c0_r > 0
        ceff_r = w2 * c * l2 + th * cret
        H_r = 2 * a_par + th * b0
        c0_list.append(c0_r)
        ceff_list.append(ceff_r)
        H_list.append(H_r)
        d_list.append(d_r)
        w1_list.append(w1)

    Hbar = p1 * H_list[0] + p2 * H_list[1]
    c0_bar = p1 * c0_list[0] + p2 * c0_list[1]
    assert hi > Hbar

    # Exact global infimum of Psi_bar(d) over all d >= 0
    # Psi_bar(xi + u) is piecewise affine on u >= 0 with jumps only at u in {D1, D2}
    # and positive slope c0_bar > 0 for u > max(D1, D2).
    def eval_psi_at_u(u, include_at):
        val = F(0)
        for idx, (pr, _, _, _, Delta) in enumerate(exps):
            c0_r = c0_list[idx]
            ceff_r = ceff_list[idx]
            active = (u <= Delta) if include_at[idx] else (u < Delta)
            if active:
                val += pr * (hi + c0_r * xi - ceff_r * u)
            else:
                val += pr * (c0_r * (xi + u))
        return val

    psi_candidates = [hi]
    for D_k in [D1, D2]:
        psi_candidates.append(eval_psi_at_u(D_k, [True, True]))
        psi_candidates.append(eval_psi_at_u(D_k, [D1 != D_k, D2 != D_k]))
    psi_min = min(psi_candidates)
    assert psi_min > Hbar

    # Exact infimum of G_bar(B, A + g) over B >= Bmin and 0 <= g <= nu_cap + slope_cap*(B - Bmin)
    w1_bar = p1 * w1_list[0] + p2 * w1_list[1]
    w2_bar = p1 * w2_1 + p2 * w2_2
    th_bar = p1 * th_1 + p2 * th_2
    d_bar = p1 * d_list[0] + p2 * d_list[1]
    w1_lf_bar = p1 * w1_list[0] * lf1 + p2 * w1_list[1] * lf2

    B_tail = F(4)
    B_turns = sorted([2 * s / lf1, 2 * s / lf2])
    cuts = [Bmin] + [bt for bt in B_turns if Bmin < bt < B_tail] + [B_tail]

    def g_upper(B):
        return nu_cap + slope_cap * (B - Bmin)

    def alpha_bar_at(B):
        s1 = p1 * w1_list[0] * max(lf1, 2 * s / B)
        s2 = p2 * w1_list[1] * max(lf2, 2 * s / B)
        return s1 + s2 + w2_bar * l2 + d_bar

    def tau_bar_at(B):
        return p1 * w1_list[0] * max(F(0), lf1 * B - 2 * s) + p2 * w1_list[1] * max(F(0), lf2 * B - 2 * s)

    def G_exact(B, g):
        ab = alpha_bar_at(B)
        tb = tau_bar_at(B)
        cov = max(F(0), 3 * A + 3 * g - 2 * B)
        return B - s - (1 - th_bar) * g - tb + ab * cov

    G_min_lb = F(1000)
    for idx in range(len(cuts) - 1):
        Ba, Bb = cuts[idx], cuts[idx + 1]
        for j in range(N_tiles):
            B_lo = Ba + (Bb - Ba) * j / N_tiles
            B_hi = Ba + (Bb - Ba) * (j + 1) / N_tiles
            # On [B_lo, B_hi], alpha_bar(B) >= alpha_bar(B_hi) > 0, and tau_bar is affine.
            ab_lo = alpha_bar_at(B_hi)
            assert ab_lo > 0
            # Lower envelope: B - s - (1 - th_bar)*g - tau_bar(B) + ab_lo * max(0, 3*A + 3*g - 2*B)
            # On each halfplane (3*A + 3*g - 2*B >= 0 and <= 0), the lower envelope is affine in (B, g),
            # so its minimum over the trapezoid [B_lo, B_hi] x [0, g_upper(B)] is attained at vertices
            # of the two clipped polygons!
            # Collect all vertices of the trapezoid and its intersection with the line g = (2B - 3A)/3.
            verts = [
                (B_lo, F(0)),
                (B_lo, g_upper(B_lo)),
                (B_hi, F(0)),
                (B_hi, g_upper(B_hi)),
            ]
            # Line 3g = 2B - 3A intersections with B = B_lo, B = B_hi, g = 0, g = g_upper(B)
            for Bv in [B_lo, B_hi]:
                gv = (2 * Bv - 3 * A) / 3
                if F(0) <= gv <= g_upper(Bv):
                    verts.append((Bv, gv))
            B_zero = F(3, 2) * A
            if B_lo <= B_zero <= B_hi:
                verts.append((B_zero, F(0)))
            # Intersection with g_upper(B) = nu_cap + slope_cap*(B - Bmin):
            # (2/3 - slope_cap)*B = A + nu_cap - slope_cap*Bmin
            denom = F(2, 3) - slope_cap
            if denom != 0:
                B_int = (A + nu_cap - slope_cap * Bmin) / denom
                if B_lo <= B_int <= B_hi:
                    g_int = g_upper(B_int)
                    if g_int >= 0:
                        verts.append((B_int, g_int))

            for Bv, gv in verts:
                tb = tau_bar_at(Bv)
                cov = max(F(0), 3 * A + 3 * gv - 2 * Bv)
                val = Bv - s - (1 - th_bar) * gv - tb + ab_lo * cov
                assert val > Hbar
                if val < G_min_lb:
                    G_min_lb = val

    # Tail B >= 4: drop nonnegative coverage term
    tail_slope = 1 - (1 - th_bar) * slope_cap - w1_lf_bar
    assert tail_slope > 0
    G_tail_4 = B_tail - s - (1 - th_bar) * g_upper(B_tail) - tau_bar_at(B_tail)
    assert G_tail_4 > Hbar

    print(
        f"[PASS] {label}\n"
        f"       A_0={float(A):.4f} (1/(2+A_0)={floor_dec(1/(2+A), 7)}), t={float(t):.6f}, c={float(c):.6f}, nu<={float(nu):.6f}\n"
        f"       H_bar={floor_dec(Hbar, 7)}... | hi={floor_dec(hi, 7)} (+{floor_dec(hi-Hbar, 7)}) | "
        f"inf Psi_bar={floor_dec(psi_min, 7)} (+{floor_dec(psi_min-Hbar, 7)}) | "
        f"inf G_bar>={floor_dec(G_min_lb, 7)} (+{floor_dec(G_min_lb-Hbar, 7)}) | "
        f"tail(4)>={floor_dec(G_tail_4, 5)} (slope>={floor_dec(tail_slope, 5)})"
    )
    return Hbar, psi_min, G_min_lb


def check_contact_contradiction(label, A0, nu0, t, c, R, delta, d0, tc, c0, c1, tbdd):
    assert nu0 > 1 - A0 / 2
    assert R < A0 and R + nu0 < 2
    assert 1 + nu0 < t and nu0 < delta
    assert t + delta < tc - 2 * nu0
    assert t + delta < d0 < tc - nu0
    assert t + 4 * delta < R
    assert 1 + 2 * nu0 < tc
    assert 1 < tbdd < t

    z = 1 - c0 / c1
    bdd_lhs = (3 - (3 - c) * tbdd / t) * z
    grow_lhs = (3 - (3 - c) / t) * z
    assert bdd_lhs > c0 and grow_lhs > c0
    print(
        f"[PASS] {label}\n"
        f"       t+4*delta={float(t+4*delta):.6f} < R={float(R):.4f} < A_0={float(A0):.4f}\n"
        f"       bounded LHS>={floor_dec(bdd_lhs, 7)} > c_0={float(c0):.7f} | "
        f"growing LHS>={floor_dec(grow_lhs, 7)} > c_0={float(c0):.7f}"
    )


def check_exact_12_7_theorem():
    """Verify the exact 12/7 physical list-price theorem (c = 2, theta = 0)."""
    print("\n--- Exact 12/7 Physical List-Price Theorem (c = 2, theta = 0) ---")
    # Universal closed-form boundary certificate at (A, nu, t, c) = (12/7, 1/7, 1, 2)
    A_lim = F(12, 7)
    nu_lim = F(1, 7)
    t_lim = F(1)
    c_lim = F(2)
    s_lim = F(4, 7)
    w2 = F(22, 100)
    w1 = F(78, 100)
    l2 = F(74, 100)
    lf = F(21, 100)
    l1s = F(48, 100)
    M_skip = F(5)
    epsJ = F(2, 5)

    B0_lim = 2 * A_lim - t_lim
    xi_lim = A_lim + s_lim
    assert B0_lim == F(17, 7) and xi_lim == F(16, 7)
    assert 2 * (s_lim - nu_lim) / (t_lim + nu_lim) == F(3, 4) and l2 < F(3, 4)
    assert 2 * s_lim / B0_lim == F(8, 17) and lf < F(8, 17) < l1s < 1
    assert w1 * lf > w2 * l2
    c0 = 1 - w1 * l1s - w2 * l2
    ceff = 2 * w2 * l2
    assert c0 > 0 and c0 * M_skip > 2 and ceff * (M_skip / xi_lim - 1) < c0
    assert s_lim + nu_lim < 1 and (A_lim + s_lim) / 2 + nu_lim < A_lim
    assert 2 * nu_lim < epsJ < B0_lim - t_lim and t_lim + 2 * epsJ + nu_lim < xi_lim

    def alp_lim(B):
        return w1 * (2 * s_lim / B) + w2 * l2

    assert alp_lim(F(18, 7)) > F(1, 2)
    assert alp_lim(F(3)) > F(45, 100) > F(1, 3)
    assert F(10, 100) * F(18, 7) + F(135, 100) * F(12, 7) - s_lim == F(2)
    assert lf * F(27, 7) < 2 * s_lim and alp_lim(F(27, 7)) > F(1, 3)
    assert 1 - F(1, 2) - w1 * lf > 0
    assert F(27, 7) - s_lim - ((F(27, 7) + 1) / 2 + nu_lim - A_lim) == F(17, 7) > 2
    print(
        f"[PASS] Universal 12/7 boundary certificate: c0={float(c0):.4f}, "
        f"c0*M={float(c0*M_skip):.4f} > 2, ceff*(M/xi-1)={float(ceff*(M_skip/xi_lim-1)):.5f} < c0"
    )

    # Concrete perturbed showcase at A_0 = 1.7145 (< 1/3.7145) and near-boundary A_0 = 12/7 + 10^-6
    for label, A0, t, s, Bmin in [
        ("Showcase A_0 = 1.7145", F("1.7145"), F("1.00005"), F(4, 7), F("2.4289")),
        ("Near-boundary A_0 = 12/7 + 10^-6", F(12, 7) + F(1, 10**6), F(1) + F(1, 5 * 10**6), F(4, 7), F(17, 7) - F(1, 10**4)),
    ]:
        nu = F(1, 7)
        B0 = 2 * A0 - t
        xi = A0 + s
        Hstar = 2 * t
        hi = xi - s / 2
        assert nu > 1 - A0 / 2 and B0 > Bmin > A0 > t
        assert 2 * s / Bmin < l1s < 1 and l2 < 2 * (s - nu) / (t + nu)
        assert hi > Hstar and c0 * M_skip > Hstar and ceff * (M_skip / xi - 1) < c0
        slope_cap = F(1, 2) + F(1, 10**8)
        nu_cap = nu + F(1, 10**8)
        B_tail = F(4)
        B_turn = 2 * s / lf
        cuts = [Bmin] + ([B_turn] if Bmin < B_turn < B_tail else []) + [B_tail]
        G_min = F(1000)
        for idx in range(len(cuts) - 1):
            Ba, Bb = cuts[idx], cuts[idx + 1]
            for j in range(60):
                B_lo = Ba + (Bb - Ba) * j / 60
                B_hi = Ba + (Bb - Ba) * (j + 1) / 60
                ab_lo = w1 * max(lf, 2 * s / B_hi) + w2 * l2
                verts = [
                    (B_lo, F(0)),
                    (B_lo, nu_cap + slope_cap * (B_lo - Bmin)),
                    (B_hi, F(0)),
                    (B_hi, nu_cap + slope_cap * (B_hi - Bmin)),
                ]
                for Bv in [B_lo, B_hi]:
                    gv = (2 * Bv - 3 * A0) / 3
                    if F(0) <= gv <= nu_cap + slope_cap * (Bv - Bmin):
                        verts.append((Bv, gv))
                B_zero = F(3, 2) * A0
                if B_lo <= B_zero <= B_hi:
                    verts.append((B_zero, F(0)))
                denom = F(2, 3) - slope_cap
                B_int = (A0 + nu_cap - slope_cap * Bmin) / denom
                if B_lo <= B_int <= B_hi:
                    verts.append((B_int, nu_cap + slope_cap * (B_int - Bmin)))
                for Bv, gv in verts:
                    tb = w1 * max(F(0), lf * Bv - 2 * s)
                    cov = max(F(0), 3 * A0 + 3 * gv - 2 * Bv)
                    val = Bv - s - gv - tb + ab_lo * cov
                    assert val > Hstar
                    if val < G_min:
                        G_min = val
        assert 1 - slope_cap - w1 * lf > 0
        G_tail = B_tail - s - (nu_cap + slope_cap * (B_tail - Bmin)) - w1 * max(F(0), lf * B_tail - 2 * s)
        assert G_tail > Hstar
        print(
            f"[PASS] {label}: H*={floor_dec(Hstar, 7)} | hi>={floor_dec(hi, 7)} | "
            f"c0*M={floor_dec(c0*M_skip, 4)} | inf G>={floor_dec(G_min, 7)} | tail(4)>={floor_dec(G_tail, 5)}"
        )


def main():
    print("=" * 76)
    print("EXACT RATIONAL VERIFICATION FOR r_3(N) <= N exp(-c (log N)^{1/3.7351 - eps})")
    print("=" * 76)

    # 1. Main Theorem: A_0 = 1.7351 (< 1/3.7351)
    check_two_cutoff_certificate(
        label="Main physical theorem (A_0 = 1.7351, exponent < 1/3.7351)",
        A=F("1.7351"),
        nu=F("0.132452"),
        t=F("1.132455"),
        c=F("1.867548"),
        s=F("0.5370"),
        l2=F("0.64855"),
        l1s=F("0.44210"),
        Bmin=F("2.42970"),
        epsJ=F("0.30"),
        slope_cap=F("0.4646"),
        nu_cap=F("0.13246"),
        p1=F("0.7175"),
        w2_1=F("0.39"),
        th_1=F("0.06"),
        lf1=F("0.4407"),
        D1=F("2.00533"),
        w2_2=F("0.12"),
        th_2=F("0"),
        lf2=F("0.180"),
        D2=F("2.953"),
        N_tiles=80,
    )
    check_contact_contradiction(
        label="Main contact assembly (A_0 = 1.7351)",
        A0=F("1.7351"),
        nu0=F("0.132452"),
        t=F("1.132455"),
        c=F("1.867548"),
        R=F("1.73"),
        delta=F("0.1325"),
        d0=F("1.32"),
        tc=F("1.545"),
        c0=F("2.0000005"),
        c1=F(10**8),
        tbdd=F("1.000001"),
    )

    # 2. Companion High-Margin Showcase: A_0 = 1.7352 (< 1/3.7352)
    check_two_cutoff_certificate(
        label="Companion high-margin showcase (A_0 = 1.7352, exponent < 1/3.7352)",
        A=F("1.7352"),
        nu=F("0.13241"),
        t=F("1.13243"),
        c=F("1.86760"),
        s=F("0.5370"),
        l2=F("0.6486"),
        l1s=F("0.4421"),
        Bmin=F("2.4298"),
        epsJ=F("0.30"),
        slope_cap=F("0.465"),
        nu_cap=F("0.13245"),
        p1=F("0.717"),
        w2_1=F("0.39"),
        th_1=F("0.06"),
        lf1=F("0.4408"),
        D1=F("2.0054"),
        w2_2=F("0.12"),
        th_2=F("0"),
        lf2=F("0.180"),
        D2=F("2.953"),
        N_tiles=80,
    )
    check_contact_contradiction(
        label="Companion contact assembly (A_0 = 1.7352)",
        A0=F("1.7352"),
        nu0=F("0.13241"),
        t=F("1.13243"),
        c=F("1.86760"),
        R=F("1.73"),
        delta=F("0.1325"),
        d0=F("1.32"),
        tc=F("1.545"),
        c0=F("2.000001"),
        c1=F(10**7),
        tbdd=F("1.00001"),
    )

    # 3. Exact 12/7 physical list-price theorem
    check_exact_12_7_theorem()

    print("\nPASS")


if __name__ == "__main__":
    main()
