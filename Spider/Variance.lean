module

public import Spider.Potential

/-!
# Four consecutive terms of the centered recurrence

Grouping by parity gives orthogonal pairs. Four applications of the
normalized operator shrink squared length by at least a factor of sixteen.
A weighted square inequality then closes the induction on path length.
-/

@[expose] public section
noncomputable section
namespace Spider.Kernel

variable {W : Type*} [Fintype W] (K : Kernel W)

private def R (f : W → ℝ) : W → ℝ := K.rho⁻¹ • K.T f
private def coeff (n : ℕ) : ℝ := (K.rho / K.rho ^ n) * K.mu n
private def ctr (n : ℕ) : W → ℝ := (K.rho^2 / K.rho ^ n) • K.h n
private def step (c : ℝ) (f : W → ℝ) : W → ℝ := c • K.d + K.R f

private theorem R_add (f g : W → ℝ) : K.R (f+g) = K.R f + K.R g := by
  rw [R, T_add, smul_add]
  rfl

private theorem R_smul (c : ℝ) (f : W → ℝ) : K.R (c • f) = c • K.R f := by
  rw [R, T_smul, smul_comm]
  rfl

private theorem R_skew (f g : W → ℝ) : ip f (K.R g) = -ip (K.R f) g := by
  rw [R, R, ip_smul_right, ip_smul_left, T_skew, mul_neg]

private theorem R_diag (f : W → ℝ) : ip f (K.R f) = 0 := by
  have e := K.R_skew f f
  rw [ip_comm (K.R f)] at e
  linarith

private theorem step_pad : K.step 0 0 = 0 := by
  have hz : K.R 0 = 0 := by simpa using K.R_smul 0 0
  rw [step, hz, zero_smul, zero_add]

private theorem combine (f g : W → ℝ) : sq (f+g) ≤ (4/3) * sq f + 4 * sq g := by
  have h := sq_nonneg (f - (3 : ℝ) • g)
  rw [sq_sub, sq_smul, ip_smul_right] at h
  rw [sq_add]
  linarith

variable [Nonempty W]

private theorem R_bound (f : W → ℝ) : sq (K.R f) ≤ sq f / 2 := by
  rw [R, sq_smul, inv_pow, inv_mul_le_iff₀ (pow_pos K.rho_pos _), K.rho_sq]
  linarith [K.T_sq_le f, mul_nonneg K.s_nonneg (sq_nonneg f)]

private theorem coeff_mem (n : ℕ) : K.coeff n ∈ Set.Icc (0 : ℝ) 1 := by
  have p := K.rho_pos
  constructor
  · exact mul_nonneg (by positivity) (K.mu_nonneg n)
  · cases n with
    | zero => simpa [coeff, K.mu_zero] using K.rho_le_one
    | succ n =>
      rw [coeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (K.mu_le n) p.le

private theorem ctr_succ (n : ℕ) : K.ctr (n+1) = K.step (K.coeff n) (K.ctr n) := by
  have p := K.rho_pos
  rw [ctr, step, coeff, ctr, K.h_succ, smul_add, smul_smul, K.R_smul, R, smul_smul]
  congr 2 <;> rw [pow_succ _ n] <;> field_simp

private theorem even_sq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    sq (x • K.d + y • K.R (K.R K.d)) ≤ K.s := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have e : sq (y • K.R (K.R K.d)) ≤ K.s := by
    rw [sq_smul]
    apply (mul_le_of_le_one_left (sq_nonneg _) (show y^2 ≤ 1 by nlinarith)).trans
    unfold s
    linarith [K.R_bound K.d, K.R_bound (K.R K.d), sq_nonneg K.d]
  have f : sq (K.d + y • K.R (K.R K.d)) ≤ K.s := by
    rw [sq_add, sq_smul, ip_smul_right, R_skew, ip_self]
    unfold s
    have a := mul_le_mul_of_nonneg_right (show y^2 ≤ y by nlinarith)
      (sq_nonneg (K.R (K.R K.d)))
    have b := mul_le_mul_of_nonneg_left (K.R_bound (K.R K.d)) hy0
    linarith [mul_nonneg hy0 (sq_nonneg (K.R K.d))]
  rw [sq_add] at f
  rw [sq_add, sq_smul, ip_smul_left]
  linarith [mul_le_mul_of_nonneg_left f hx0, mul_le_mul_of_nonneg_left e
    (sub_nonneg.mpr hx1), mul_le_mul_of_nonneg_right (show x^2 ≤ x by nlinarith)
      (sq_nonneg K.d)]

private theorem four_sq {a b c d' : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d' ∈ Set.Icc (0 : ℝ) 1) :
    sq ((a • K.d + c • K.R (K.R K.d)) + K.R (b • K.d + d' • K.R (K.R K.d))) ≤
      (3 / 2) * K.s := by
  have hodd := K.R_bound (b • K.d + d' • K.R (K.R K.d))
  have hcross : ip (a • K.d + c • K.R (K.R K.d)) (K.R (b • K.d + d' • K.R (K.R K.d))) = 0 := by
    have e : ip K.d (K.R (K.R (K.R K.d))) = 0 := by
      rw [K.R_skew, K.R_diag, neg_zero]
    have f : ip (K.R (K.R K.d)) (K.R K.d) = 0 := by rw [ip_comm, K.R_diag]
    simp only [K.R_add, K.R_smul, ip_add_right, ip_add_left, ip_smul_left, ip_smul_right,
      e, f, K.R_diag, mul_zero, add_zero]
  rw [sq_add, hcross]
  linarith [K.even_sq ha hc, K.even_sq hb hd]

private theorem block {a b c d' : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d' ∈ Set.Icc (0 : ℝ) 1)
    {u : W → ℝ} (hu : sq u ≤ (8/3) * K.s) :
    sq (K.step a (K.step b (K.step c (K.step d' u)))) ≤ (8/3) * K.s := by
  have eq : K.step a (K.step b (K.step c (K.step d' u))) =
      ((a • K.d + c • K.R (K.R K.d)) + K.R (b • K.d + d' • K.R (K.R K.d))) +
      K.R (K.R (K.R (K.R u))) := by
    simp only [step, K.R_add, K.R_smul, add_assoc, add_comm, add_left_comm]
  rw [eq]
  apply (combine _ _).trans
  linarith [K.four_sq ha hb hc hd, K.R_bound u, K.R_bound (K.R u),
    K.R_bound (K.R (K.R u)), K.R_bound (K.R (K.R (K.R u)))]

private theorem ctr_bound (n : ℕ) : sq (K.ctr n) ≤ (8/3) * K.s := by
  have z : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have p : K.ctr 0 = 0 := by rw [ctr, K.h_zero, smul_zero]
  have h0 : sq (0 : W → ℝ) ≤ (8/3) * K.s := by
    simp only [sq, ip, Pi.zero_apply, mul_zero, Finset.expect_const_zero]
    exact mul_nonneg (by norm_num) K.s_nonneg
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rwa [p]
    | 1 =>
      simpa only [K.ctr_succ, p, K.step_pad] using K.block (K.coeff_mem 0) z z z h0
    | 2 =>
      simpa only [K.ctr_succ, p, K.step_pad] using K.block (K.coeff_mem 1) (K.coeff_mem 0) z z h0
    | 3 =>
      simpa only [K.ctr_succ, p, K.step_pad] using
        K.block (K.coeff_mem 2) (K.coeff_mem 1) (K.coeff_mem 0) z h0
    | n+4 =>
      rw [K.ctr_succ, K.ctr_succ, K.ctr_succ, K.ctr_succ]
      exact K.block (K.coeff_mem _) (K.coeff_mem _) (K.coeff_mem _) (K.coeff_mem _)
        (ih n (by omega))

theorem variance (j : ℕ) : sq ((K.rho / K.rho ^ j) • K.h (j+1)) ≤ 8 / 3 * K.s := by
  have h := K.ctr_bound (j+1)
  have p := K.rho_pos
  rw [ctr, show K.rho ^ 2 / K.rho ^ (j+1) = K.rho / K.rho ^ j by
    rw [pow_succ _ j]
    field_simp] at h
  exact h

end Spider.Kernel
