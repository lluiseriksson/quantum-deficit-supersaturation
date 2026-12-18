"""Pytest verification suite with adversarial negative controls for
Horodecki-Oppenheim-Sen-Synak (PRA 2005) / Modi et al. (RMP 2012) resolution.
"""

from fractions import Fraction
from pathlib import Path
import sys

import mpmath as mp
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hp  # noqa: E402


def test_zero_float_ast_and_full_pass() -> None:
    counts = vzf.assert_zero_float_ast(REPO_ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0)
    vzf.verify_exact_matrices()
    vzf.verify_theorem_1_and_4()
    vzf.verify_theorem_2()
    vzf.verify_theorem_3()


def test_hp_50_digit_pass() -> None:
    hp.main()


def test_negative_control_d2_does_not_violate_michal() -> None:
    """Adversarial control: for d = 2, alpha_2 is the pure singlet and
    satisfies 2 E_r(alpha_2) + S(alpha_2) = 2 log_2(2) with zero excess."""
    d = 2
    exc = vzf.log2_interval(Fraction(2 * (d - 1), d))
    assert exc == (Fraction(0), Fraction(0))
    # Regularized PPT bound is tight (equality) at d = 2:
    assert 2 * d ** 3 - (d + 2) ** 2 * (d - 1) == 0


def test_negative_control_werner_below_threshold_no_violation() -> None:
    """Adversarial control: full-rank Werner states with p in [1/2, p_c(d))
    do NOT violate 2 E_r + S <= 2 log_2 d, even though they are entangled for p > 1/2."""
    for d, p_below in [(3, Fraction(85, 100)), (4, Fraction(75, 100)), (5, Fraction(70, 100))]:
        lm = vzf.log2_interval(Fraction(d - 1, d))
        lp = vzf.log2_interval(Fraction(d + 1, d))
        exc = vzf.iv_add(
            vzf.iv_add(vzf.iv_sub((Fraction(1), Fraction(1)), vzf.h2_interval(p_below)), vzf.iv_scale(p_below, lm)),
            vzf.iv_scale(1 - p_below, lp),
        )
        assert exc[1] < 0, f"Expected no violation below p_c({d}) at p={p_below}"


def test_negative_control_two_copy_separable_kills_excess_on_alpha_d() -> None:
    """Adversarial control: two-copy separable state |Phi_d><Phi_d|_{A1A2} x |Phi_d><Phi_d|_{B1B2}
    gives overlap (d-1)/(2d) > 1/4, pulling E_{R,sep}(alpha_d^{x2})/2 <= I(alpha_d)/2."""
    for d in [3, 4, 5, 10]:
        ov2 = Fraction(d - 1, 2 * d)
        assert Fraction(1, 4) < ov2 < Fraction(1, 2)
        # - (1/2) log2((d-1)/(2d)) == (1/2) * (1 + log2(d/(d-1))) == I(alpha_d)/2
        lhs = vzf.iv_scale(Fraction(1, 2), vzf.log2_interval(Fraction(2 * d, d - 1)))
        rhs = vzf.iv_scale(Fraction(1, 2), vzf.iv_add((Fraction(1), Fraction(1)), vzf.log2_interval(Fraction(d, d - 1))))
        assert lhs[0] <= rhs[1] and rhs[0] <= lhs[1]


def test_negative_control_bell_diagonal_product_and_pure_bell() -> None:
    """Adversarial control: pure Bell state (1,0,0,0) has Delta/I = 1/2 (not > 1/2),
    and classical-mixture (1/2,1/2,0,0) has Delta = 0 < I/2."""
    mp.mp.dps = 50
    # Pure Bell state: I = 2, Delta = 1 -> Delta/I = 1/2
    p_bell = [mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(0)]
    I_bell = 2 - hp.H_dist(p_bell)
    D_bell = 1 + hp.h2(p_bell[0] + p_bell[1]) - hp.H_dist(p_bell)
    assert abs(D_bell / I_bell - mp.mpf("0.5")) < mp.mpf("1e-45")

    # Equal mixture of 2 Bell states: p = (1/2, 1/2, 0, 0) -> I = 1, Delta = 0
    p_mix = [mp.mpf("0.5"), mp.mpf("0.5"), mp.mpf(0), mp.mpf(0)]
    I_mix = 2 - hp.H_dist(p_mix)
    D_mix = 1 + hp.h2(p_mix[0] + p_mix[1]) - hp.H_dist(p_mix)
    assert abs(I_mix - 1) < mp.mpf("1e-45")
    assert abs(D_mix) < mp.mpf("1e-45")


def test_negative_control_ln_interval_rejects_nonpositive() -> None:
    """Adversarial control: ln_interval must reject non-positive rational inputs."""
    with pytest.raises(AssertionError):
        vzf.ln_interval(Fraction(0))
    with pytest.raises(AssertionError):
        vzf.ln_interval(Fraction(-1, 2))
