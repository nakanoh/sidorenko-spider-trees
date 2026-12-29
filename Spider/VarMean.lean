module

public import Spider.Alt
public import Spider.Potential

/-! Fourth-root scaling and the recurrence for a centered leg. -/

@[expose] public section
noncomputable section
namespace Spider.Kernel

variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

theorem lam_pos : 0 < K.lam := Real.sqrt_pos.2 K.rho_pos

theorem lam_sq : K.lam ^ 2 = K.rho := Real.sq_sqrt K.rho_pos.le

theorem lam_pow_four : K.lam ^ 4 = 1 - K.s := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, K.lam_sq, K.rho_sq]

theorem lam_le_one : K.lam ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using K.rho_le_one⟩

theorem a_zero : K.a 0 = 1 := by simp [a, K.mu_zero]

theorem a_nonneg (n : ℕ) : 0 ≤ K.a n :=
  div_nonneg (K.mu_nonneg n) (pow_nonneg K.lam_pos.le _)

theorem a_le (n : ℕ) : K.a (n+1) ≤ K.lam ^ n / K.lam := by
  have hl := K.lam_pos
  rw [a, div_le_div_iff₀ (by positivity) hl, pow_succ]
  have h := K.mu_le n
  rw [← K.lam_sq, ← pow_mul, mul_comm 2, pow_mul, pow_two] at h
  nlinarith [mul_le_mul_of_nonneg_right h hl.le]

omit [Nonempty W] in
theorem v_eq (n : ℕ) : K.v n = (K.lam / K.lam ^ n) • K.h n := by
  funext x
  rw [v, Pi.smul_apply, smul_eq_mul]
  ring

theorem v_zero : K.v 0 = 0 := by rw [K.v_eq, K.h_zero, smul_zero]

omit [Nonempty W] in
theorem B_eq (f : W → ℝ) : K.B f = K.lam⁻¹ • K.T f := by
  funext x
  rw [B, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

omit [Nonempty W] in
theorem B_add (f g : W → ℝ) : K.B (f + g) = K.B f + K.B g := by
  rw [K.B_eq, K.T_add, smul_add, ← K.B_eq, ← K.B_eq]

omit [Nonempty W] in
theorem B_sub (f g : W → ℝ) : K.B (f - g) = K.B f - K.B g := by
  rw [K.B_eq, K.T_sub, smul_sub, ← K.B_eq, ← K.B_eq]

omit [Nonempty W] in
theorem B_smul (c : ℝ) (f : W → ℝ) : K.B (c • f) = c • K.B f := by
  rw [K.B_eq, K.T_smul, smul_comm, ← K.B_eq]

omit [Nonempty W] in
theorem B_zero : K.B 0 = 0 := by simpa using K.B_smul 0 0

omit [Nonempty W] in
theorem B_skew (f g : W → ℝ) : ip f (K.B g) = -ip (K.B f) g := by
  rw [K.B_eq, K.B_eq, ip_smul_right, ip_smul_left, K.T_skew, mul_neg]

omit [Nonempty W] in
theorem B_ortho (f : W → ℝ) : ip f (K.B f) = 0 := by
  have e := K.B_skew f f
  rw [ip_comm (K.B f)] at e
  linarith

theorem B_sharp (f : W → ℝ) : sq (K.B f) ≤ ((1 - K.s) / 2) * sq f := by
  have hp := K.rho_pos
  have hs := K.s_le
  have hρ : 1 - K.s ≤ K.rho := by nlinarith [K.rho_sq, K.rho_le_one]
  rw [K.B_eq, sq_smul, inv_pow, K.lam_sq, inv_mul_le_iff₀ hp]
  refine (K.T_sq_le f).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg f)
  nlinarith [_root_.sq_nonneg K.s, mul_le_mul_of_nonneg_right hρ (show 0 ≤ 1 - K.s by linarith)]

theorem B_sq (f : W → ℝ) : sq (K.B f) ≤ sq f / 2 := by
  nlinarith [K.B_sharp f, mul_nonneg K.s_nonneg (sq_nonneg f)]

theorem v_succ (n : ℕ) : K.v (n+1) = K.a n • K.d + K.B (K.v n) := by
  have hl := K.lam_pos
  rw [K.v_eq, K.v_eq, K.h_succ, a, smul_add, smul_smul, K.B_smul, K.B_eq, smul_smul]
  congr 2 <;> rw [pow_succ] <;> field_simp

theorem a_succ (n : ℕ) :
    K.a (n+1) = K.a n / K.lam - ip K.d (K.v n) / K.lam ^ 2 := by
  have hl := K.lam_pos
  rw [a, a, K.mu_succ, K.v_eq, ip_smul_right, pow_succ]
  field_simp

end Spider.Kernel
