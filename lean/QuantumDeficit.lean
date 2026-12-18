/-
Formal algebraic and integer-certificate layer (Lean 4.36.0, Init-only) for:
  "Resolution of the Horodecki-Oppenheim-Sen-Synak Two-Way Quantum Deficit
   Super-Saturation Problem and Noise-Entanglement Trade-Off Across All Dimensions"
Author: Lluis Eriksson

Exact scope: proves all-dimension algebraic, polynomial, and integer-power
inequalities over Nat and Int used in Theorems 1-4 (exact Nat/Int kernel proofs, standard Lean kernel axioms [propext, Quot.sound]).
-/

namespace QuantumDeficit

/-- Theorem 1 (all d >= 3): argument of log_2(2(d-1)/d) strictly exceeds 1. -/
theorem antisym_michal_excess_arg_gt_one (d : Nat) (hd : 3 <= d) :
    d < 2 * (d - 1) := by
  omega

/-- Theorem 1 (all d >= 2): strict monotonicity of 2(d-1)/d in d,
    certifying strict monotonicity of both excess log_2(2(d-1)/d)
    and super-saturation ratio Delta(alpha_d) / I(alpha_d). -/
theorem antisym_excess_arg_strict_mono (d : Nat) (hd : 2 <= d) :
    2 * ((d - 1) * (d + 1)) < 2 * (d * d) := by
  have h1 : d = (d - 1) + 1 := by omega
  have h2 : (d - 1) * (d + 1) + 1 = d * d := by
    have h3 : d + 1 = (d - 1) + 2 := by omega
    rw [h3]
    conv => rhs; rw [h1]
    have hm1 : (d - 1) * ((d - 1) + 2) = (d - 1) * (d - 1) + (d - 1) * 2 := Nat.mul_add _ _ _
    have hm2 : ((d - 1) + 1) * ((d - 1) + 1) =
        (d - 1) * (d - 1) + (d - 1) * 1 + 1 * (d - 1) + 1 * 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  omega

/-- Theorem 1 (all d >= 2): exact 2-to-1 rank identity rank(D(alpha_d)) = 2 * rank(alpha_d),
    certifying S(D(alpha_d)) - S(alpha_d) = 1 bit. -/
theorem antisym_dephasing_rank_identity (d : Nat) (hd : 2 <= d) :
    2 * (d * (d - 1) / 2) = d * (d - 1) := by
  have hEven : d * (d - 1) % 2 = 0 := by
    have hm : d % 2 = 0 \/ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
    rcases hm with h0 | h1
    · have hk : d = 2 * (d / 2) := by omega
      have hmul : d * (d - 1) = 2 * ((d / 2) * (d - 1)) := by
        rw [← Nat.mul_assoc, ← hk]
      omega
    · have hk : d - 1 = 2 * ((d - 1) / 2) := by omega
      have hmul : d * (d - 1) = 2 * (d * ((d - 1) / 2)) := by
        conv => lhs; rw [hk]
        rw [Nat.mul_left_comm]
      omega
  omega

/-- Theorem 4 (all integers d): exact factorization 2 d^3 - (d+2)^2 (d-1) = (d+1)(d-2)^2. -/
theorem reg_ppt_exact_factorization (d : Int) :
    2 * (d * d * d) - (d + 2) * (d + 2) * (d - 1) = (d + 1) * ((d - 2) * (d - 2)) := by
  have hL : (d + 2) * (d + 2) * (d - 1) = d * d * d + 3 * (d * d) - 4 := by
    have a1 : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [a1, Int.mul_sub, Int.add_mul, Int.add_mul]
    have b2 : (4 * d) * d = 4 * (d * d) := by rw [Int.mul_assoc]
    have b3 : (d * d) * 1 = d * d := Int.mul_one _
    have b4 : (4 * d) * 1 = 4 * d := Int.mul_one _
    omega
  have hR : (d + 1) * ((d - 2) * (d - 2)) = d * d * d - 3 * (d * d) + 4 := by
    have a1 : (d - 2) * (d - 2) = d * d - 4 * d + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [a1, Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul]
    have b1 : d * (d * d) = d * d * d := by rw [Int.mul_assoc]
    have b2 : d * (4 * d) = 4 * (d * d) := by
      rw [← Int.mul_assoc, Int.mul_comm d 4, Int.mul_assoc]
    omega
  omega

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -x := by omega
    have hprod : 0 <= (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Theorem 4 (all d >= 2): Horodecki et al. Eq. (Michal2) holds for all d >= 2,
    since (d+2)^2 (d-1) <= 2 d^3. -/
theorem reg_ppt_tradeoff_all_d (d : Int) (hd : 2 <= d) :
    (d + 2) * (d + 2) * (d - 1) <= 2 * (d * d * d) := by
  have hf := reg_ppt_exact_factorization d
  have hsq : 0 <= (d - 2) * (d - 2) := int_sq_nonneg (d - 2)
  have hp : 0 <= (d + 1) * ((d - 2) * (d - 2)) := Int.mul_nonneg (by omega) hsq
  omega

/-- Theorem 4 (all d >= 3): Horodecki et al. Eq. (Michal2) is strict on alpha_d for all d >= 3. -/
theorem reg_ppt_tradeoff_strict (d : Int) (hd : 3 <= d) :
    (d + 2) * (d + 2) * (d - 1) < 2 * (d * d * d) := by
  have hf := reg_ppt_exact_factorization d
  have h1 : 0 < d - 2 := by omega
  have hsq : 0 < (d - 2) * (d - 2) := Int.mul_pos h1 h1
  have hp : 0 < (d + 1) * ((d - 2) * (d - 2)) := Int.mul_pos (by omega) hsq
  omega

/-- Theorem 4 (all d >= 2): two-copy separable overlap (d-1)/(2d) lies in [1/4, 1/2). -/
theorem two_copy_overlap_bounds (d : Nat) (hd : 2 <= d) :
    d <= 2 * (d - 1) /\ 2 * (d - 1) < 2 * d :=
  ⟨by omega, by omega⟩

/-- Theorem 4 (all d >= 2): Matsumoto-Yura purity contraction algebra ((d-2)+1) = d-1. -/
theorem werner_holevo_purity_algebra (d : Int) (_hd : 2 <= d) :
    (d - 2) + 1 = d - 1 /\ (d - 1) * ((d - 2) + 1) = (d - 1) * (d - 1) := by
  have h : (d - 2) + 1 = d - 1 := by omega
  exact ⟨h, by rw [h]⟩

/-- Theorem 4 (all d >= 3): separable symmetric state sigma_d satisfies
    Delta^{->,infty}(sigma_d) = (d-1)/(d+1) >= 1/2 > I(sigma_d)/2. -/
theorem sym_state_supersat_d_ge_3 (d : Nat) (hd : 3 <= d) :
    d + 1 <= 2 * (d - 1) := by
  omega

/-- Theorem 3 (d = 2): 2^4 < 3^3 certifies log_2(3) > 4/3, hence
    Delta_CLOCC(sigma_2) = 1/3 > 1 - (1/2) log_2(3) = I(sigma_2)/2. -/
theorem two_qubit_sym_supersat_int :
    (2 : Nat) ^ 4 < 3 ^ 3 := by
  omega

/-- Theorem 3 (d = 2): exact integer-power certificates for c_1 = 1 - R_* in (1/6, 1/5)
    and Vertex C inflection point s_0 = log_2(3/2) in (1/2, 2/3). -/
theorem bell_diag_c1_and_inflection_certs :
    (2 : Nat) ^ 19 < 3 ^ 12 /\ (3 : Nat) ^ 5 < 2 ^ 8 /\
    2 * (2 : Nat) ^ 2 < 3 ^ 2 /\ (3 : Nat) ^ 3 < 2 ^ 2 * 2 ^ 3 :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 3 (universally quantified over all rationals s > 1/2 and c_1 < 1/5):
    numerator of Phi_B''(s) is strictly positive on (1/2, 1). -/
theorem bell_diag_vertexB_num_pos (s_num s_den c_num c_den : Int)
    (hs_den : 0 < s_den) (hc_den : 0 < c_den)
    (hs : s_den < 2 * s_num) (hc : 5 * c_num < c_den) :
    0 < 3 * ((c_den - c_num) * s_num) - c_den * s_den := by
  have hs_pos : 0 < s_num := by omega
  have h1 : 4 * c_den < 5 * (c_den - c_num) := by omega
  have h2 : (4 * c_den) * s_num < (5 * (c_den - c_num)) * s_num :=
    Int.mul_lt_mul_of_pos_right h1 hs_pos
  have h2' : 4 * (c_den * s_num) < 5 * ((c_den - c_num) * s_num) := by
    simpa [Int.mul_assoc] using h2
  have h3 : c_den * s_den < c_den * (2 * s_num) :=
    Int.mul_lt_mul_of_pos_left hs hc_den
  have h3' : c_den * s_den < 2 * (c_den * s_num) := by
    have : c_den * (2 * s_num) = 2 * (c_den * s_num) := by
      rw [← Int.mul_assoc, Int.mul_comm c_den 2, Int.mul_assoc]
    omega
  have hcs : 0 < c_den * s_num := Int.mul_pos hc_den hs_pos
  -- 5 * (c_den * s_den) < 10 * (c_den * s_num) < 12 * (c_den * s_num) < 15 * ((c_den - c_num) * s_num)
  omega

/-- Theorem 3 (universally quantified over all rationals s > 2/3 and c_1 < 1/5):
    numerator of Phi_A''(s) is strictly positive on (2/3, 1). -/
theorem bell_diag_vertexA_num_pos (s_num s_den c_num c_den : Int)
    (hs_den : 0 < s_den) (hc_den : 0 < c_den)
    (hs : 2 * s_den < 3 * s_num) (hc : 5 * c_num < c_den) :
    0 < 2 * ((c_den - c_num) * s_num) - c_den * s_den := by
  have hs_pos : 0 < s_num := by omega
  have h1 : 4 * c_den < 5 * (c_den - c_num) := by omega
  have h2 : (4 * c_den) * s_num < (5 * (c_den - c_num)) * s_num :=
    Int.mul_lt_mul_of_pos_right h1 hs_pos
  have h2' : 4 * (c_den * s_num) < 5 * ((c_den - c_num) * s_num) := by
    simpa [Int.mul_assoc] using h2
  have h3 : c_den * (2 * s_den) < c_den * (3 * s_num) :=
    Int.mul_lt_mul_of_pos_left hs hc_den
  have h3L : c_den * (2 * s_den) = 2 * (c_den * s_den) := by
    rw [← Int.mul_assoc, Int.mul_comm c_den 2, Int.mul_assoc]
  have h3R : c_den * (3 * s_num) = 3 * (c_den * s_num) := by
    rw [← Int.mul_assoc, Int.mul_comm c_den 3, Int.mul_assoc]
  have h3' : 2 * (c_den * s_den) < 3 * (c_den * s_num) := by omega
  have hcs : 0 < c_den * s_num := Int.mul_pos hc_den hs_pos
  -- 10 * (c_den * s_den) < 15 * (c_den * s_num) < 16 * (c_den * s_num) < 20 * ((c_den - c_num) * s_num)
  omega

/-- Theorem 3 (universally quantified over all rationals c_1 in (0, 1/5)):
    linear numerator N_C(s) = (2 - 3 c_1) - 3(1 - c_1) s is strictly positive at s = 1/2
    and strictly negative at s = 2/3, with strictly negative slope. -/
theorem bell_diag_vertexC_sign_change (c_num c_den : Int)
    (hc_lo : 0 < c_num) (hc_hi : 5 * c_num < c_den) :
    0 < c_den - 3 * c_num /\ -c_num < 0 /\ -3 * (c_den - c_num) < 0 :=
  ⟨by omega, by omega, by omega⟩

/-- Theorem 2: step-by-step integer certificate for e > 27/10, (27/10)^5 > 143,
    and 143^4 > 9 * (5^5 * 11^4), certifying e^20 > 5^5 * 11^4 and the bilinear
    net contraction factor 1 - 2(1/5) - (1/5)^2 = 14/25. -/
theorem random_subspace_concentration_certs :
    27 * 24 < 65 * 10 /\
    143 * (10 : Nat) ^ 5 < 27 ^ 5 /\
    9 * ((5 : Nat) ^ 5 * 11 ^ 4) < 143 ^ 4 /\
    (25 : Int) - 2 * 5 - 1 = 14 :=
  ⟨by omega, by omega, by omega, by omega⟩


/-- Theorem 3(4) (general two-qubit separable-ball witness, Case 2):
    for all non-negative integers u1, u2, u3, u4, sum of squares <= square of sum. -/
theorem two_qubit_ball_case2_purity (u1 u2 u3 u4 : Int)
    (h1 : 0 <= u1) (h2 : 0 <= u2) (h3 : 0 <= u3) (h4 : 0 <= u4) :
    u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 <=
      (u1 + u2 + u3 + u4) * (u1 + u2 + u3 + u4) := by
  have p12 : 0 <= u1 * u2 := Int.mul_nonneg h1 h2
  have p13 : 0 <= u1 * u3 := Int.mul_nonneg h1 h3
  have p14 : 0 <= u1 * u4 := Int.mul_nonneg h1 h4
  have p23 : 0 <= u2 * u3 := Int.mul_nonneg h2 h3
  have p24 : 0 <= u2 * u4 := Int.mul_nonneg h2 h4
  have p34 : 0 <= u3 * u4 := Int.mul_nonneg h3 h4
  have hexp : (u1 + u2 + u3 + u4) * (u1 + u2 + u3 + u4) =
      u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 +
      2 * (u1 * u2) + 2 * (u1 * u3) + 2 * (u1 * u4) +
      2 * (u2 * u3) + 2 * (u2 * u4) + 2 * (u3 * u4) := by
    simp only [Int.add_mul, Int.mul_add]
    have c21 : u2 * u1 = u1 * u2 := Int.mul_comm u2 u1
    have c31 : u3 * u1 = u1 * u3 := Int.mul_comm u3 u1
    have c41 : u4 * u1 = u1 * u4 := Int.mul_comm u4 u1
    have c32 : u3 * u2 = u2 * u3 := Int.mul_comm u3 u2
    have c42 : u4 * u2 = u2 * u4 := Int.mul_comm u4 u2
    have c43 : u4 * u3 = u3 * u4 := Int.mul_comm u4 u3
    omega
  omega

/-- Theorem 3(4) (two-qubit Hilbert-Schmidt separable ball PPT contradiction):
    for every negative rational u = u_num / u_den < 0, u^2 + (1 - u)^2 / 3 > 1 / 3. -/
theorem two_qubit_ppt_negative_eig_contradiction (u_num u_den : Int)
    (hd : 0 < u_den) (hu : u_num < 0) :
    u_den * u_den < 3 * (u_num * u_num) + (u_den - u_num) * (u_den - u_num) := by
  have hsq : 0 < u_num * u_num := by
    have hneg : 0 < -u_num := by omega
    have hp : 0 < (-u_num) * (-u_num) := Int.mul_pos hneg hneg
    have heq : (-u_num) * (-u_num) = u_num * u_num := Int.neg_mul_neg u_num u_num
    omega
  have hcross : 0 < u_den * (-u_num) := Int.mul_pos hd (by omega)
  have hexp : (u_den - u_num) * (u_den - u_num) =
      u_den * u_den + 2 * (u_den * (-u_num)) + u_num * u_num := by
    have h1 : u_den - u_num = u_den + (-u_num) := by omega
    rw [h1, Int.add_mul, Int.mul_add, Int.mul_add]
    have h2 : (-u_num) * u_den = u_den * (-u_num) := Int.mul_comm (-u_num) u_den
    have h3 : (-u_num) * (-u_num) = u_num * u_num := Int.neg_mul_neg u_num u_num
    omega
  omega

/-- Remark on Theorem 1(3): qutrit d = 3, p = 2/3 < p_c(3) satisfies
    Delta_CLOCC = (13 - 5 log_2 5)/6 > 1/6 = I/2, certified by 5^5 < 2^12. -/
theorem qutrit_werner_twothirds_supersat :
    (5 : Nat) ^ 5 < 2 ^ 12 := by
  omega

end QuantumDeficit
