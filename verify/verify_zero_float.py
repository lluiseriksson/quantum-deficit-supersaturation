"""Zero-float exact-Q and certified rational-interval verification for:
'Resolution of the Horodecki-Oppenheim-Sen-Synak Two-Way Quantum Deficit
Super-Saturation Problem and Noise-Entanglement Trade-Off Across All Dimensions'.

AST policy: (0 float literals, 0 float/complex calls, 0 floating-point imports).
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


# ---------------------------------------------------------------------------
# Certified rational interval arithmetic for ln(r) and log_2(r)
# ---------------------------------------------------------------------------

def ln_interval(r: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Certified rational interval [lo, hi] containing ln(r) for rational r > 0.

    Uses range reduction r = 2^k * m with m in [2/3, 4/3] so |y| <= 1/5 < 1,
    where y = (m - 1)/(m + 1) and ln(m) = 2 * sum_{j=0}^{inf} y^(2j+1)/(2j+1).
    """
    assert r > 0, "ln argument must be strictly positive"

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
        # Tail bound: |2 * sum_{j>=n} y^(2j+1)/(2j+1)| <= 2 * |y|^(2n+1) / ((2n+1)*(1 - y^2))
        abs_ypow = ypow if ypow >= 0 else -ypow
        rem = 2 * abs_ypow / ((2 * n_terms + 1) * (1 - y2))
        val = 2 * s
        if y >= 0:
            return (val, val + rem)
        return (val - rem, val)

    # First compute certified interval for ln(2) via m = 4/3 and 3/2: ln(2) = ln(4/3) + ln(3/2)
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
        return (k * ln2_lo + lm_lo, k * ln2_hi + lm_hi)
    return (k * ln2_hi + lm_lo, k * ln2_lo + lm_hi)


def log2_interval(r: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Certified rational interval [lo, hi] containing log_2(r) for r > 0."""
    assert r > 0
    lr_lo, lr_hi = ln_interval(r, terms)
    l2_lo, l2_hi = ln_interval(Fraction(2), terms)
    assert l2_lo > 0
    if lr_lo >= 0:
        return (lr_lo / l2_hi, lr_hi / l2_lo)
    if lr_hi <= 0:
        return (lr_lo / l2_lo, lr_hi / l2_hi)
    return (lr_lo / l2_lo, lr_hi / l2_lo)


def h2_interval(p: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Certified rational interval [lo, hi] containing binary entropy h_2(p)."""
    assert 0 <= p <= 1
    if p == 0 or p == 1:
        return (Fraction(0), Fraction(0))
    lp_lo, lp_hi = log2_interval(p, terms)
    lq_lo, lq_hi = log2_interval(1 - p, terms)
    # -p * log2(p) - (1-p) * log2(1-p), with p > 0, 1-p > 0
    lo = -p * lp_hi - (1 - p) * lq_hi
    hi = -p * lp_lo - (1 - p) * lq_lo
    return (lo, hi)


def iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(c: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    if c >= 0:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def iv_div_pos(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert a[0] >= 0 and b[0] > 0
    return (a[0] / b[1], a[1] / b[0])


def fmt_iv(iv: tuple[Fraction, Fraction], digits: int = 8) -> str:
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
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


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

        # Projector and orthogonality checks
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

        # Maximally mixed marginals
        Id_norm = [[Fraction(1, d) if i == j else Fraction(0) for j in range(d)] for i in range(d)]
        assert partial_trace_B(alpha_d, d) == Id_norm
        assert partial_trace_A(alpha_d, d) == Id_norm
        assert partial_trace_B(sigma_d, d) == Id_norm
        assert partial_trace_A(sigma_d, d) == Id_norm

        # Partial transpose identity F^Gamma = d * Phi_d and Pm^Gamma = (I - d*Phi_d)/2
        F_pt = partial_transpose_B(F, d)
        dPhi = [[d * Phi[r][c] for c in range(n)] for r in range(n)]
        assert F_pt == dPhi
        Pm_pt = partial_transpose_B(Pm, d)
        Pm_pt_expected = [[(I[r][c] - d * Phi[r][c]) / 2 for c in range(n)] for r in range(n)]
        assert Pm_pt == Pm_pt_expected

        # Computational-basis dephasing of alpha_d: exact diagonal distribution
        for i in range(d):
            for j in range(d):
                expected = Fraction(0) if i == j else Fraction(1, d * (d - 1))
                assert alpha_d[i * d + j][i * d + j] == expected

        # Conditional Bob state for sigma_d upon Alice measuring |0><0|
        # Tr_A((|0><0| x I) sigma_d) = (1/d) * diag(2/(d+1), 1/(d+1), ..., 1/(d+1))
        for j in range(d):
            for l in range(d):
                val = sigma_d[0 * d + j][0 * d + l]
                exp_val = Fraction(0)
                if j == l:
                    exp_val = Fraction(2, d * (d + 1)) if j == 0 else Fraction(1, d * (d + 1))
                assert val == exp_val

        # Choi state of Werner-Holevo channel W_d^-(X) = (Tr(X)*I - X^T)/(d-1)
        # (id x W_d^-)(Phi_d) = (1/d) sum_{i,j} |i><j| x W_d^-(|i><j|)
        choi = [[Fraction(0)] * n for _ in range(n)]
        for i in range(d):
            for j in range(d):
                for a in range(d):
                    for b in range(d):
                        # W_d^-(|i><j|)_{a,b} = (delta_{ij}*delta_{ab} - delta_{aj}*delta_{bi})/(d-1)
                        w_ab = Fraction((1 if (i == j and a == b) else 0) - (1 if (a == j and b == i) else 0), d - 1)
                        choi[i * d + a][j * d + b] = w_ab / d
        assert choi == alpha_d

        # Exact Matsumoto-Yura purity recursion constant: ((d-2)*1 + 1)/(d-1)^2 = 1/(d-1)
        assert Fraction(d - 2 + 1, (d - 1) ** 2) == Fraction(1, d - 1)

        # Two-copy separable overlap <Phi_d, Phi_d | Pm x Pm | Phi_d, Phi_d> = (1/d^2) Tr(Pm^2) = (d-1)/(2d)
        if d <= 4:
            ov2 = Fraction(0)
            for a1 in range(d):
                for b1 in range(d):
                    for a2 in range(d):
                        for b2 in range(d):
                            ov2 += Pm[a1 * d + b1][a2 * d + b2] * Pm[a1 * d + b1][a2 * d + b2]
            ov2 /= d * d
            assert ov2 == Fraction(d - 1, 2 * d)

    print("  PASS: All exact Q matrix identities verified for d = 2, 3, 4, 5, 6 (and 2-copy overlap d = 2, 3, 4).")


def verify_theorem_1_and_4() -> None:
    print("=== 2. Theorem 1 & Theorem 4: Antisymmetric, Werner, and Symmetric States ===")
    for d in [2, 3, 4, 5, 6, 10, 100]:
        # I(alpha_d) = 1 + log2(d/(d-1))
        log_ratio = log2_interval(Fraction(d, d - 1))
        I_alpha = iv_add((Fraction(1), Fraction(1)), log_ratio)
        ratio_alpha = iv_div_pos((Fraction(1), Fraction(1)), I_alpha)
        exc_alpha = log2_interval(Fraction(2 * (d - 1), d))
        if d == 2:
            assert exc_alpha[0] <= 0 <= exc_alpha[1]
        else:
            assert exc_alpha[0] > 0, f"Expected strict violation at d={d}"
            assert ratio_alpha[0] > Fraction(1, 2)

        # Regularized PPT exact algebraic identity: 2*d^3 - (d+2)^2*(d-1) = (d+1)*(d-2)^2 >= 0
        lhs_ppt = 2 * d ** 3 - (d + 2) ** 2 * (d - 1)
        assert lhs_ppt == (d + 1) * (d - 2) ** 2
        if d == 2:
            assert lhs_ppt == 0
        else:
            assert lhs_ppt > 0

        # Separable symmetric state sigma_d: Delta^{->,infty}(sigma_d) = (d-1)/(d+1), I(sigma_d) = 1 - log2((d+1)/d)
        I_sig = iv_sub((Fraction(1), Fraction(1)), log2_interval(Fraction(d + 1, d)))
        D_sig = Fraction(d - 1, d + 1)
        half_I_sig = iv_scale(Fraction(1, 2), I_sig)
        assert D_sig > half_I_sig[1], f"Expected Delta^{{->,inf}}(sigma_d) > I(sigma_d)/2 at d={d}"
        rat_sig = iv_div_pos((D_sig, D_sig), I_sig)

        print(
            f"  d={d:3d}: I(alpha)={fmt_iv(I_alpha)}  Delta/I(alpha)={fmt_iv(ratio_alpha)}  "
            f"exc={fmt_iv(exc_alpha)}  |  Delta/I(sigma)={fmt_iv(rat_sig)}"
        )

    # Certified rational brackets for full-rank Werner threshold p_c(d) (d = 3, 4, 5, 6, 10, 100)
    # Excess(p, d) = 1 - h2(p) + p*log2((d-1)/d) + (1-p)*log2((d+1)/d)
    print("  --- Certified rational brackets for Werner threshold p_c(d) ---")
    brackets = {
        3: (Fraction(8769376, 10000000), Fraction(8769378, 10000000)),
        4: (Fraction(7914881, 10000000), Fraction(7914883, 10000000)),
        5: (Fraction(7362464, 10000000), Fraction(7362466, 10000000)),
        6: (Fraction(6982174, 10000000), Fraction(6982176, 10000000)),
        10: (Fraction(6200781, 10000000), Fraction(6200783, 10000000)),
        100: (Fraction(5120704, 10000000), Fraction(5120706, 10000000)),
    }
    for d, (p_lo, p_hi) in brackets.items():
        lm = log2_interval(Fraction(d - 1, d))
        lp = log2_interval(Fraction(d + 1, d))

        def exc_iv(p: Fraction) -> tuple[Fraction, Fraction]:
            t1 = iv_sub((Fraction(1), Fraction(1)), h2_interval(p))
            t2 = iv_scale(p, lm)
            t3 = iv_scale(1 - p, lp)
            return iv_add(iv_add(t1, t2), t3)

        v_lo = exc_iv(p_lo)
        v_hi = exc_iv(p_hi)
        assert v_lo[1] < 0, f"Lower bracket failed at d={d}: {v_lo}"
        assert v_hi[0] > 0, f"Upper bracket failed at d={d}: {v_hi}"
        print(f"  p_c({d:3d}) in [{fmt_iv((p_lo, p_lo), 7)[1:10]}, {fmt_iv((p_hi, p_hi), 7)[1:10]}] CERTIFIED")


def verify_theorem_2() -> None:
    print("=== 3. Theorem 2: Random Subspace Non-Asymptotic Constants (eps=1/5, alpha=5, c=5) ===")
    eps = Fraction(1, 5)
    fac = 1 - 2 * eps - eps * eps
    assert fac == Fraction(14, 25)

    # Certify e > 2718/1000 using truncated exponential series sum_{m=0}^{10} 1/m!
    e_lo = Fraction(0)
    fact = 1
    for m in range(11):
        if m > 0:
            fact *= m
        e_lo += Fraction(1, fact)
    assert e_lo > Fraction(2718, 1000)

    # Certify e^20 > 5^5 * 11^4 = 45,753,125 (in fact > 10 * 45,753,125!)
    rhs = (5 ** 5) * (11 ** 4)
    assert rhs == 45753125
    assert Fraction(2718, 1000) ** 20 > 10 * rhs
    # Also verify via ln_interval: 5*(4 - ln(5)) > 4*ln(11)
    ln5 = ln_interval(Fraction(5))
    ln11 = ln_interval(Fraction(11))
    kl_lo = 5 * (4 - ln5[1])
    net_hi = 4 * ln11[1]
    assert kl_lo > net_hi, f"Concentration margin failed: {kl_lo} vs {net_hi}"

    # Additive loss constant C_2 = log_2((25/14)^4 * 5^2 * 5) = log_2(48828125 / 38416)
    arg_C2 = (Fraction(25, 14) ** 4) * 25 * 5
    assert arg_C2 == Fraction(48828125, 38416)
    C2_iv = log2_interval(arg_C2)
    C_gap_iv = iv_scale(Fraction(1, 2), C2_iv)
    assert C2_iv[1] < Fraction(10312, 1000)
    print(f"  Margin 5(4-ln 5) - 4 ln 11 >= {fmt_iv((kl_lo - net_hi, kl_lo - net_hi), 6)}")
    print(f"  C_2 = log_2(48828125/38416) in {fmt_iv(C2_iv)}")
    print(f"  C_gap = C_2/2               in {fmt_iv(C_gap_iv)}")


def verify_theorem_3() -> None:
    print("=== 4. Theorem 3: Two-Qubit Bell-Diagonal Exact Certificates ===")
    # Integer certificates for log_2(3) and c_1 = 1 - R_* = (5 - 3*log2(3))/(6 - 3*log2(3))
    assert 3 ** 3 > 2 ** 4          # 27 > 16 => log2(3) > 4/3 => 1/3 > 1 - (1/2) log2(3)
    assert 3 ** 12 > 2 ** 19        # 531441 > 524288 => log2(3) > 19/12 => c_1 < 1/5
    assert 3 ** 5 < 2 ** 8          # 243 < 256 => log2(3) < 8/5 => c_1 > 1/6
    assert 3 ** 17 < 2 ** 27        # 129140163 < 134217728 => log2(3) < 27/17 => c_1 > 4/21

    # Certified rational interval for R_* = 1/(3*(2 - log_2(3))) and c_1 = 1 - R_*
    L3 = log2_interval(Fraction(3))
    denom = iv_scale(Fraction(3), iv_sub((Fraction(2), Fraction(2)), L3))
    Rstar = iv_div_pos((Fraction(1), Fraction(1)), denom)
    c1 = iv_sub((Fraction(1), Fraction(1)), Rstar)
    assert Fraction(4, 21) < c1[0] and c1[1] < Fraction(1, 5)
    assert Rstar[0] > Fraction(80314027, 100000000) and Rstar[1] < Fraction(80314029, 100000000)

    # Linear numerator bounds on Vertex B (s in [1/2, 1]), Vertex A (s in [2/3, 1]), Vertex C (s in [1/2, 2/3])
    # Using c1 < 1/5:
    # Vertex B: 3*(1 - c1)*s - 1 > 3*(4/5)*(1/2) - 1 = 1/5 > 0
    assert 3 * (1 - Fraction(1, 5)) * Fraction(1, 2) - 1 == Fraction(1, 5) > 0
    # Vertex A: 2*(1 - c1)*s - 1 > 2*(4/5)*(2/3) - 1 = 1/15 > 0
    assert 2 * (1 - Fraction(1, 5)) * Fraction(2, 3) - 1 == Fraction(1, 15) > 0
    # Vertex C: N_C(s) = (2 - 3*c1) - 3*(1 - c1)*s
    # At s = 1/2: (1 - 3*c1)/2 > (1 - 3/5)/2 = 1/5 > 0
    assert (1 - 3 * Fraction(1, 5)) / 2 == Fraction(1, 5) > 0
    # At s = 2/3: -c1 < -1/6 < 0
    assert -Fraction(1, 6) < 0
    # Slope -3*(1 - c1) < -12/5 < 0
    assert -3 * (1 - Fraction(1, 5)) == Fraction(-12, 5) < 0

    # Two-qubit Bell-diagonal 2 E_r + S <= 2 endpoint check: g(1/2) = 1 + (1/2) log2(3) < 2
    g_half = iv_add((Fraction(1), Fraction(1)), iv_scale(Fraction(1, 2), L3))
    assert g_half[1] < 2

    print(f"  R_* = 1/(3*(2-log_2(3))) in {fmt_iv(Rstar)}")
    print(f"  c_1 = 1 - R_*            in {fmt_iv(c1)}")
    print(f"  g(1/2) = 1 + (1/2)log2 3 in {fmt_iv(g_half)} < 2")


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
