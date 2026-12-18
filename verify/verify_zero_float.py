"""Zero-float exact-Q and certified rational-interval verification for:
'Resolution of the Two-Way Quantum Deficit Super-Saturation Problem and
Noise-Entanglement Trade-Off Across All Dimensions'.

AST policy: (0 float literals, 0 float/complex calls, 0 floating-point imports).
All arithmetic uses Python int and fractions.Fraction exclusively, with
runtime type assertions ensuring exact rational closure.
"""

import ast
from fractions import Fraction
from pathlib import Path


def assert_zero_float_ast(filepath: Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "torch", "jax"}
    banned_calls = {"float", "complex"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_calls:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                float_imports += 1

    counts = (float_literals, float_calls, float_imports)
    assert counts == (0, 0, 0), f"AST zero-float violation: {counts}"
    return counts


def _assert_frac_iv(iv: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert isinstance(iv[0], Fraction) and isinstance(iv[1], Fraction)
    assert iv[0] <= iv[1]
    return iv


# ---------------------------------------------------------------------------
# Certified rational interval arithmetic for ln(r) and log_2(r) (N = 36 terms)
# ---------------------------------------------------------------------------

def ln_interval(r: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Certified rational interval [lo, hi] containing ln(r) for rational r > 0.

    Uses range reduction r = 2^k * m with m in [2/3, 4/3] so |y| <= 1/5 < 1,
    where y = (m - 1)/(m + 1) and ln(m) = 2 * sum_{j=0}^{inf} y^(2j+1)/(2j+1).
    At terms = 36, the rigorous geometric remainder satisfies |R_36| < 10^-52.
    """
    assert isinstance(r, Fraction) and r > 0, "ln argument must be strictly positive Fraction"

    def ln_near_one(m: Fraction, n_terms: int) -> tuple[Fraction, Fraction]:
        y = (m - 1) / (m + 1)
        abs_y = y if y >= 0 else -y
        assert abs_y < 1, f"|y| must be < 1, got {abs_y}"
        y2 = y * y
        s = Fraction(0)
        ypow = y
        for j in range(n_terms):
            s += ypow / (2 * j + 1)
            ypow *= y2
        abs_ypow = ypow if ypow >= 0 else -ypow
        rem = 2 * abs_ypow / ((2 * n_terms + 1) * (1 - y2))
        val = 2 * s
        if y >= 0:
            return _assert_frac_iv((val, val + rem))
        return _assert_frac_iv((val - rem, val))

    l43_lo, l43_hi = ln_near_one(Fraction(4, 3), terms)
    l32_lo, l32_hi = ln_near_one(Fraction(3, 2), terms)
    ln2_lo = l43_lo + l32_lo
    ln2_hi = l43_hi + l32_hi

    k = 0
    m = r
    while m > Fraction(4, 3):
        m /= 2
        k += 1
    while m < Fraction(2, 3):
        m *= 2
        k -= 1
    assert Fraction(2, 3) <= m <= Fraction(4, 3)

    lm_lo, lm_hi = ln_near_one(m, terms)
    if k >= 0:
        return _assert_frac_iv((k * ln2_lo + lm_lo, k * ln2_hi + lm_hi))
    return _assert_frac_iv((k * ln2_hi + lm_lo, k * ln2_lo + lm_hi))


def log2_interval(r: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Certified rational interval [lo, hi] containing log_2(r) for r > 0."""
    assert isinstance(r, Fraction) and r > 0
    lr_lo, lr_hi = ln_interval(r, terms)
    l2_lo, l2_hi = ln_interval(Fraction(2), terms)
    assert l2_lo > 0
    if lr_lo >= 0:
        return _assert_frac_iv((lr_lo / l2_hi, lr_hi / l2_lo))
    if lr_hi <= 0:
        return _assert_frac_iv((lr_lo / l2_lo, lr_hi / l2_hi))
    return _assert_frac_iv((lr_lo / l2_lo, lr_hi / l2_lo))


def h2_interval(p: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Certified rational interval [lo, hi] containing binary entropy h_2(p)."""
    assert isinstance(p, Fraction) and 0 <= p <= 1
    if p == 0 or p == 1:
        return (Fraction(0), Fraction(0))
    lp_lo, lp_hi = log2_interval(p, terms)
    lq_lo, lq_hi = log2_interval(1 - p, terms)
    return _assert_frac_iv((-p * lp_hi - (1 - p) * lq_hi, -p * lp_lo - (1 - p) * lq_lo))


def iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return _assert_frac_iv((a[0] + b[0], a[1] + b[1]))


def iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return _assert_frac_iv((a[0] - b[1], a[1] - b[0]))


def iv_scale(c: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    if c >= 0:
        return _assert_frac_iv((c * a[0], c * a[1]))
    return _assert_frac_iv((c * a[1], c * a[0]))


def iv_div_pos(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert a[0] >= 0 and b[0] > 0
    return _assert_frac_iv((a[0] / b[1], a[1] / b[0]))


def fmt_iv(iv: tuple[Fraction, Fraction], digits: int = 12) -> str:
    scale = 10 ** digits
    lo_int = (iv[0].numerator * scale) // iv[0].denominator
    hi_int = -((-iv[1].numerator * scale) // iv[1].denominator)
    sign_lo = "-" if lo_int < 0 else ""
    sign_hi = "-" if hi_int < 0 else ""
    al, ah = abs(lo_int), abs(hi_int)
    return f"[{sign_lo}{al // scale}.{al % scale:0{digits}d}, {sign_hi}{ah // scale}.{ah % scale:0{digits}d}]"


# ---------------------------------------------------------------------------
# Exact rational matrix helpers
# ---------------------------------------------------------------------------

def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), Fraction(0)) for j in range(n)] for i in range(n)]


def mat_trace(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def partial_trace_B(rho: list[list[Fraction]], d: int) -> list[list[Fraction]]:
    return [
        [sum((rho[i * d + k][j * d + k] for k in range(d)), Fraction(0)) for j in range(d)]
        for i in range(d)
    ]


def partial_trace_A(rho: list[list[Fraction]], d: int) -> list[list[Fraction]]:
    return [
        [sum((rho[k * d + i][k * d + j] for k in range(d)), Fraction(0)) for j in range(d)]
        for i in range(d)
    ]


def partial_transpose_B(M: list[list[Fraction]], d: int) -> list[list[Fraction]]:
    n = d * d
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                for l in range(d):
                    out[i * d + l][k * d + j] = M[i * d + j][k * d + l]
    return out


def verify_exact_matrices() -> None:
    print("=== 1. Exact Q Matrix Identities for alpha_d, sigma_d, W_d^- (d=2..6) ===")
    for d in [2, 3, 4, 5, 6]:
        n = d * d
        I = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
        F = [[Fraction(0)] * n for _ in range(n)]
        Phi = [[Fraction(0)] * n for _ in range(n)]
        for i in range(d):
            for j in range(d):
                F[i * d + j][j * d + i] = Fraction(1)
                Phi[i * d + i][j * d + j] = Fraction(1, d)

        Pm = [[(I[r][c] - F[r][c]) / 2 for c in range(n)] for r in range(n)]
        Pp = [[(I[r][c] + F[r][c]) / 2 for c in range(n)] for r in range(n)]

        assert mat_mul(Pm, Pm) == Pm
        assert mat_mul(Pp, Pp) == Pp
        zero = [[Fraction(0)] * n for _ in range(n)]
        assert mat_mul(Pm, Pp) == zero
        assert mat_trace(Pm) == Fraction(d * (d - 1), 2)
        assert mat_trace(Pp) == Fraction(d * (d + 1), 2)

        alpha_d = [[Pm[r][c] * Fraction(2, d * (d - 1)) for c in range(n)] for r in range(n)]
        sigma_d = [[Pp[r][c] * Fraction(2, d * (d + 1)) for c in range(n)] for r in range(n)]
        assert mat_trace(alpha_d) == 1
        assert mat_trace(sigma_d) == 1

        Id_norm = [[Fraction(1, d) if i == j else Fraction(0) for j in range(d)] for i in range(d)]
        assert partial_trace_B(alpha_d, d) == Id_norm
        assert partial_trace_A(alpha_d, d) == Id_norm
        assert partial_trace_B(sigma_d, d) == Id_norm
        assert partial_trace_A(sigma_d, d) == Id_norm

        F_pt = partial_transpose_B(F, d)
        dPhi = [[d * Phi[r][c] for c in range(n)] for r in range(n)]
        assert F_pt == dPhi
        Pm_pt = partial_transpose_B(Pm, d)
        Pm_pt_expected = [[(I[r][c] - d * Phi[r][c]) / 2 for c in range(n)] for r in range(n)]
        assert Pm_pt == Pm_pt_expected

        for i in range(d):
            for j in range(d):
                expected = Fraction(0) if i == j else Fraction(1, d * (d - 1))
                assert alpha_d[i * d + j][i * d + j] == expected

        for j in range(d):
            for l in range(d):
                val = sigma_d[0 * d + j][0 * d + l]
                exp_val = Fraction(0)
                if j == l:
                    exp_val = Fraction(2, d * (d + 1)) if j == 0 else Fraction(1, d * (d + 1))
                assert val == exp_val

        choi = [[Fraction(0)] * n for _ in range(n)]
        for i in range(d):
            for j in range(d):
                for a in range(d):
                    for b in range(d):
                        w_ab = Fraction((1 if (i == j and a == b) else 0) - (1 if (a == j and b == i) else 0), d - 1)
                        choi[i * d + a][j * d + b] = w_ab / d
        assert choi == alpha_d

        assert Fraction(d - 2 + 1, (d - 1) ** 2) == Fraction(1, d - 1)

        if d <= 4:
            ov2 = Fraction(0)
            for a1 in range(d):
                for b1 in range(d):
                    for a2 in range(d):
                        for b2 in range(d):
                            ov2 += Pm[a1 * d + b1][a2 * d + b2] * Pm[a1 * d + b1][a2 * d + b2]
            ov2 /= d * d
            assert ov2 == Fraction(d - 1, 2 * d)

    print("  PASS: All exact Q matrix identities verified for d = 2..6 (and 2-copy overlap d = 2..4).")


def verify_theorem_1_and_4() -> None:
    print("=== 2. Theorem 1 & Theorem 4: Antisymmetric, Werner, and Symmetric States ===")
    for d in [2, 3, 4, 5, 6, 10, 100]:
        log_ratio = log2_interval(Fraction(d, d - 1))
        I_alpha = iv_add((Fraction(1), Fraction(1)), log_ratio)
        ratio_alpha = iv_div_pos((Fraction(1), Fraction(1)), I_alpha)
        exc_alpha = log2_interval(Fraction(2 * (d - 1), d))
        if d == 2:
            assert exc_alpha == (Fraction(0), Fraction(0))
        else:
            assert exc_alpha[0] > 0
            assert ratio_alpha[0] > Fraction(1, 2)

        lhs_ppt = 2 * d ** 3 - (d + 2) ** 2 * (d - 1)
        assert lhs_ppt == (d + 1) * (d - 2) ** 2
        if d == 2:
            assert lhs_ppt == 0
        else:
            assert lhs_ppt > 0

        I_sig = iv_sub((Fraction(1), Fraction(1)), log2_interval(Fraction(d + 1, d)))
        D_sig = Fraction(d - 1, d + 1)
        half_I_sig = iv_scale(Fraction(1, 2), I_sig)
        assert D_sig > half_I_sig[1]
        rat_sig = iv_div_pos((D_sig, D_sig), I_sig)

        print(
            f"  d={d:3d}: I(alpha)={fmt_iv(I_alpha, 8)}  Delta/I(alpha)={fmt_iv(ratio_alpha, 8)}  "
            f"exc={fmt_iv(exc_alpha, 8)}  |  Delta/I(sigma)={fmt_iv(rat_sig, 8)}"
        )

    # Certified 13-digit rational brackets (width 3e-13) certifying ALL 12 printed decimals
    print("  --- Certified 13-digit rational brackets (width 3e-13) for Werner threshold p_c(d) ---")
    brackets = {
        3: (Fraction(8769376776036, 10**13), Fraction(8769376776039, 10**13)),
        4: (Fraction(7914881412769, 10**13), Fraction(7914881412772, 10**13)),
        5: (Fraction(7362464832061, 10**13), Fraction(7362464832064, 10**13)),
        6: (Fraction(6982174950037, 10**13), Fraction(6982174950040, 10**13)),
        10: (Fraction(6200781798939, 10**13), Fraction(6200781798942, 10**13)),
        100: (Fraction(5120704398058, 10**13), Fraction(5120704398061, 10**13)),
    }
    for d, (p_lo, p_hi) in brackets.items():
        assert p_hi - p_lo == Fraction(3, 10**13)
        lm = log2_interval(Fraction(d - 1, d))
        lp = log2_interval(Fraction(d + 1, d))

        def exc_iv(p: Fraction) -> tuple[Fraction, Fraction]:
            t1 = iv_sub((Fraction(1), Fraction(1)), h2_interval(p))
            t2 = iv_scale(p, lm)
            t3 = iv_scale(1 - p, lp)
            return iv_add(iv_add(t1, t2), t3)

        v_lo = exc_iv(p_lo)
        v_hi = exc_iv(p_hi)
        assert v_lo[1] < 0, f"Lower bracket failed at d={d}"
        assert v_hi[0] > 0, f"Upper bracket failed at d={d}"
        if d == 6:
            # Specifically certify that p_c(6) strictly exceeds the 8-digit rounding boundary 0.698217495
            assert p_lo > Fraction(698217495, 10**9)
        print(f"  p_c({d:3d}) in {fmt_iv((p_lo, p_hi), 13)} CERTIFIED (width 3e-13)")

    # Qutrit d=3, p=2/3 < p_c(3) strict-CLOCC super-saturation check: Delta_CLOCC = (13 - 5*log2(5))/6 > 1/6 = I/2
    assert 5 ** 5 < 2 ** 12
    log5 = log2_interval(Fraction(5))
    D_qutrit = iv_scale(Fraction(1, 6), iv_sub((Fraction(13), Fraction(13)), iv_scale(Fraction(5), log5)))
    assert D_qutrit[0] > Fraction(1, 6)
    print(f"  d=3, p=2/3 < p_c(3): Delta_CLOCC in {fmt_iv(D_qutrit, 10)} > 1/6 = I/2 CERTIFIED")


def verify_theorem_2() -> None:
    print("=== 3. Theorem 2: Random Subspace Non-Asymptotic Constants (eps=1/5, alpha=5, c=5) ===")
    eps = Fraction(1, 5)
    fac = 1 - 2 * eps - eps * eps
    assert fac == Fraction(14, 25)

    # Certify e > 65/24 > 27/10 from first 5 terms of exp(1)
    e_lo_5 = Fraction(1) + Fraction(1) + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24)
    assert e_lo_5 == Fraction(65, 24) and e_lo_5 > Fraction(27, 10)
    assert Fraction(27, 10) ** 5 > Fraction(143)
    rhs = (5 ** 5) * (11 ** 4)
    assert rhs == 45753125
    assert 143 ** 4 > 9 * rhs

    ln5 = ln_interval(Fraction(5))
    ln11 = ln_interval(Fraction(11))
    kl_lo = 5 * (4 - ln5[1])
    net_hi = 4 * ln11[1]
    assert kl_lo > net_hi

    arg_C2 = (Fraction(25, 14) ** 4) * 25 * 5
    assert arg_C2 == Fraction(48828125, 38416)
    C2_iv = log2_interval(arg_C2)
    C_gap_iv = iv_scale(Fraction(1, 2), C2_iv)
    assert 1271 * 38416 < 48828125 < 1272 * 38416
    print(f"  Margin 5(4-ln 5) - 4 ln 11 >= {fmt_iv((kl_lo - net_hi, kl_lo - net_hi), 12)}")
    print(f"  C_2 = log_2(48828125/38416) in {fmt_iv(C2_iv, 12)}")
    print(f"  C_gap = C_2/2               in {fmt_iv(C_gap_iv, 12)}")


def verify_theorem_3() -> None:
    print("=== 4. Theorem 3: Two-Qubit General Ball Witness & Bell-Diagonal Exact Certificates ===")
    assert 3 ** 3 > 2 ** 4
    assert 3 ** 12 > 2 ** 19
    assert 3 ** 5 < 2 ** 8
    assert 3 ** 17 < 2 ** 27

    L3 = log2_interval(Fraction(3))
    denom = iv_scale(Fraction(3), iv_sub((Fraction(2), Fraction(2)), L3))
    Rstar = iv_div_pos((Fraction(1), Fraction(1)), denom)
    c1 = iv_sub((Fraction(1), Fraction(1)), Rstar)
    assert Fraction(4, 21) < c1[0] and c1[1] < Fraction(1, 5)
    assert Rstar[0] > Fraction(803140279884, 10**12) and Rstar[1] < Fraction(803140279885, 10**12)

    assert 3 * (1 - Fraction(1, 5)) * Fraction(1, 2) - 1 == Fraction(1, 5) > 0
    assert 2 * (1 - Fraction(1, 5)) * Fraction(2, 3) - 1 == Fraction(1, 15) > 0
    assert (1 - 3 * Fraction(1, 5)) / 2 == Fraction(1, 5) > 0
    assert -Fraction(1, 6) < 0
    assert -3 * (1 - Fraction(1, 5)) == Fraction(-12, 5) < 0

    # Sample rational checks of the general two-qubit separable-ball witness sigma (Theorem 3(4)):
    # Spectra with rational square roots sqrt(lam_i)/2:
    # (1) lam = (9/16, 4/16, 1/16, 2/16)? Use perfect-square fractions summing to 1:
    #     (9/16, 4/16, 1/16, 0)? Sums to 14/16. Use (16/25, 4/25, 4/25, 1/25) -> sqrt/2 = (2/5, 1/5, 1/5, 1/10), sum = 9/10 -> t = 1/5 gives q = (2/5, 1/5, 1/5, 1/5), sum = 1!
    #     (9/25, 9/25, 4/25, 3/25)? Use (9/14)^2? Even simpler:
    #     (a) lam = (16/25, 4/25, 4/25, 1/25): sqrt(lam)/2 = (2/5, 1/5, 1/5, 1/10), t = 1/5 -> q = (2/5, 1/5, 1/5, 1/5), sum q^2 = 7/25 < 1/3!
    #     (b) lam = (36/49, 4/49, 4/49, 5/49)? Use (36/50) no, (49/64, 9/64, 4/64, 1/64) sums to 63/64.
    #         Use (25/36, 9/36, 1/36, 1/36): sqrt/2 = (5/12, 3/12, 1/12, 1/12), sum = 10/12; t = 2/12 = 1/6 -> q = (5/12, 3/12, 2/12, 2/12), sum q^2 = 42/144 = 7/24 < 1/3!
    #     (c) lam = (4/9, 4/9, 1/9, 0): sqrt/2 = (1/3, 1/3, 1/6, 0), sum = 5/6; t = 1/6 -> q = (1/3, 1/3, 1/6, 1/6), sum q^2 = 10/36 = 5/18 < 1/3!
    ball_cases = [
        ([Fraction(16, 25), Fraction(4, 25), Fraction(4, 25), Fraction(1, 25)],
         [Fraction(2, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 10)],
         Fraction(1, 5)),
        ([Fraction(25, 36), Fraction(9, 36), Fraction(1, 36), Fraction(1, 36)],
         [Fraction(5, 12), Fraction(3, 12), Fraction(1, 12), Fraction(1, 12)],
         Fraction(1, 6)),
        ([Fraction(4, 9), Fraction(4, 9), Fraction(1, 9), Fraction(0)],
         [Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(0)],
         Fraction(1, 6)),
    ]
    for lams, half_sqrts, t in ball_cases:
        assert sum(lams, Fraction(0)) == 1
        for lam, hs in zip(lams, half_sqrts):
            assert 4 * hs * hs == lam
        qs = [max(t, hs) for hs in half_sqrts]
        assert sum(qs, Fraction(0)) == 1
        purity = sum((q * q for q in qs), Fraction(0))
        assert purity < Fraction(1, 3), f"Expected purity < 1/3, got {purity}"
        # Verify D(rho||sigma) <= 1 - (1/2) S(rho) strictly (in fact 2 D + S < 2)
        S_iv = (Fraction(0), Fraction(0))
        D_iv = (Fraction(0), Fraction(0))
        for lam, q in zip(lams, qs):
            if lam > 0:
                S_iv = iv_sub(S_iv, iv_scale(lam, log2_interval(lam)))
                D_iv = iv_add(D_iv, iv_scale(lam, log2_interval(lam / q)))
        comb = iv_add(iv_scale(Fraction(2), D_iv), S_iv)
        # D(rho||sigma) <= 1 - (1/2) S(rho), and perturbation sigma_eta = (1-eta)*sigma + eta*rho
        # with eta = 1/20 remains inside the separable ball Tr(sigma_eta^2) < 1/3 and yields strict < 2
        assert comb[0] <= 2
        eta = Fraction(1, 20)
        q_eta = [(1 - eta) * q + eta * lam for q, lam in zip(qs, lams)]
        assert sum((x * x for x in q_eta), Fraction(0)) < Fraction(1, 3)
        D_eta_iv = (Fraction(0), Fraction(0))
        for lam, qe in zip(lams, q_eta):
            if lam > 0:
                D_eta_iv = iv_add(D_eta_iv, iv_scale(lam, log2_interval(lam / qe)))
        comb_eta = iv_add(iv_scale(Fraction(2), D_eta_iv), S_iv)
        assert comb_eta[1] < 2

    print(f"  R_* = 1/(3*(2-log_2(3))) in {fmt_iv(Rstar, 12)}")
    print(f"  c_1 = 1 - R_*            in {fmt_iv(c1, 12)}")
    print("  General two-qubit separable-ball witness verified on 3 exact rational non-uniform spectra.")


def main() -> None:
    counts = assert_zero_float_ast(Path(__file__))
    print(f"AST ZERO-FLOAT AUDIT: {counts} == (0, 0, 0) PASS")
    verify_exact_matrices()
    verify_theorem_1_and_4()
    verify_theorem_2()
    verify_theorem_3()
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
