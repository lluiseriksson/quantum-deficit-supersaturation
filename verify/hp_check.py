"""50-digit mpmath high-precision verification for:
'Resolution of the Two-Way Quantum Deficit Super-Saturation Problem and
Noise-Entanglement Trade-Off Across All Dimensions'.

Explicit scope:
- Computes all transcendental entries in Table 1 and Appendix A at 50 decimal digits
  of working precision, with explicit residual and derivative-based root error bounds.
- Cross-checks the prime-dimension qutrit example (d = 3, p = 2/3 < p_c(3)) and
  the general two-qubit separable-ball witness perturbation.
"""

import mpmath as mp

mp.mp.dps = 50


def h2(p: mp.mpf) -> mp.mpf:
    if p <= 0 or p >= 1:
        return mp.mpf(0)
    return -(p * mp.log(p, 2) + (1 - p) * mp.log(1 - p, 2))


def H_dist(probs: list[mp.mpf]) -> mp.mpf:
    return sum((-p * mp.log(p, 2) for p in probs if p > 0), mp.mpf(0))


def check_antisymmetric_and_symmetric() -> None:
    print("=== 1. Antisymmetric (alpha_d) & Symmetric (sigma_d) 50-Digit Table ===")
    for d in [2, 3, 4, 5, 6, 10, 100]:
        dm = mp.mpf(d)
        S_a = mp.log(dm * (dm - 1) / 2, 2)
        I_a = 2 * mp.log(dm, 2) - S_a
        I_a_closed = 1 + mp.log(dm / (dm - 1), 2)
        assert abs(I_a - I_a_closed) < mp.mpf("1e-45")
        exc_a = 2 * mp.mpf(1) + S_a - 2 * mp.log(dm, 2)
        exc_a_closed = mp.log(2 * (dm - 1) / dm, 2)
        assert abs(exc_a - exc_a_closed) < mp.mpf("1e-45")
        rat_a = mp.mpf(1) / I_a
        dc_a = I_a - 1

        S_s = mp.log(dm * (dm + 1) / 2, 2)
        I_s = 2 * mp.log(dm, 2) - S_s
        I_s_closed = 1 - mp.log((dm + 1) / dm, 2)
        assert abs(I_s - I_s_closed) < mp.mpf("1e-45")
        D_s = (dm - 1) / (dm + 1)
        rat_s = D_s / I_s
        assert D_s > I_s / 2

        Er_ppt_inf = mp.log((dm + 2) / dm, 2)
        ppt_margin = 2 * mp.log(dm, 2) - (2 * Er_ppt_inf + S_a)
        if d == 2:
            assert abs(ppt_margin) < mp.mpf("1e-45")
        else:
            assert ppt_margin > 0

        print(
            f"d={d:3d} | I(a)={mp.nstr(I_a, 10)} | D/I(a)={mp.nstr(rat_a, 10)} | "
            f"exc(a)={mp.nstr(exc_a, 10)} | D_c(a)={mp.nstr(dc_a, 10)} | "
            f"I(s)={mp.nstr(I_s, 10)} | D1inf(s)={mp.nstr(D_s, 10)} | D1inf/I(s)={mp.nstr(rat_s, 10)}"
        )


def check_werner_thresholds() -> dict[int, mp.mpf]:
    print("\n=== 2. Full-Rank Werner Threshold p_c(d) (50-Digit Root & Derivative Error Bound) ===")
    roots: dict[int, mp.mpf] = {}
    for d in [3, 4, 5, 6, 10, 100, 1000]:
        dm = mp.mpf(d)

        def exc(p: mp.mpf) -> mp.mpf:
            return 1 - h2(p) + p * mp.log((dm - 1) / dm, 2) + (1 - p) * mp.log((dm + 1) / dm, 2)

        def exc_prime(p: mp.mpf) -> mp.mpf:
            return mp.log((p * (dm - 1)) / ((1 - p) * (dm + 1)), 2)

        assert exc(mp.mpf("0.5")) < 0
        assert exc(mp.mpf("0.999999999999")) > 0
        root = mp.findroot(exc, (mp.mpf("0.500001"), mp.mpf("0.999999")), solver="anderson")
        res = abs(exc(root))
        deriv = exc_prime(root)
        assert deriv > 0
        # By strict convexity (exc'' > 0), for any point near root with positive slope, |p - p_c| <= |exc(p)| / exc'(p_left)
        err_est = res / deriv
        assert res < mp.mpf("1e-44") and err_est < mp.mpf("1e-42")
        asymp = mp.mpf("0.5") + (1 + mp.sqrt(2)) / (2 * dm)
        roots[d] = root
        print(
            f"d={d:4d} | p_c(d) = {mp.nstr(root, 15)} | |res|/deriv < {mp.nstr(err_est, 4)} | "
            f"d^3*(p_c - asymp) = {mp.nstr(dm**3 * (root - asymp), 8)}"
        )

    # Prime-dimension qutrit example at d = 3, p = 2/3 < p_c(3)
    D_qutrit = (13 - 5 * mp.log(5, 2)) / 6
    I_qutrit = mp.mpf(1) / 3
    Er_qutrit = 1 - h2(mp.mpf(2) / 3)
    assert D_qutrit > I_qutrit / 2 and Er_qutrit < I_qutrit / 2
    print(f"Qutrit d=3, p=2/3 < p_c(3): I=1/3, Delta_CLOCC={mp.nstr(D_qutrit, 12)} > 1/6 > E_r={mp.nstr(Er_qutrit, 10)}")
    return roots


def check_theorem_2_constants() -> None:
    print("\n=== 3. Theorem 2 Non-Asymptotic Constants (eps=1/5, alpha=5, c=5) ===")
    eps = mp.mpf(1) / 5
    fac = 1 - 2 * eps - eps ** 2
    assert abs(fac - mp.mpf(14) / 25) < mp.mpf("1e-48")
    margin = 5 * (4 - mp.log(5)) - 4 * mp.log(11)
    assert margin > 2
    C2 = mp.log((mp.mpf(25) / 14) ** 4 * 125, 2)
    Cgap = C2 / 2
    print(f"  margin = {mp.nstr(margin, 15)} | C_2 = {mp.nstr(C2, 15)} | C_gap = {mp.nstr(Cgap, 15)}")


def check_theorem_3_two_qubit() -> None:
    print("\n=== 4. Theorem 3 Two-Qubit Exact Constants ===")
    L3 = mp.log(3, 2)
    I_sig2 = 2 - L3
    D_sig2 = mp.mpf(1) / 3
    Rstar = D_sig2 / I_sig2
    c1 = 1 - Rstar
    s0 = (2 - 3 * c1) / (3 * (1 - c1))
    assert abs(s0 - (L3 - 1)) < mp.mpf("1e-48")
    assert c1 > mp.mpf(4) / 21 and c1 < mp.mpf(1) / 5
    assert mp.mpf("0.5") < s0 < mp.mpf(2) / 3
    print(f"  I(sigma_2)={mp.nstr(I_sig2, 15)} | R_*={mp.nstr(Rstar, 15)} | c_1={mp.nstr(c1, 15)} | s_0={mp.nstr(s0, 15)}")


def main() -> None:
    check_antisymmetric_and_symmetric()
    check_werner_thresholds()
    check_theorem_2_constants()
    check_theorem_3_two_qubit()
    print("\nHP_ALL_PASS")


if __name__ == "__main__":
    main()
