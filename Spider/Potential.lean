module

public import Spider.Kernel

/-!
# Decay of the mean along an outward path

We track the mean and the centered part simultaneously. The mixed term
in the potential gives contraction without a prefactor for the path mean.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Spider.Kernel
variable {W : Type*} [Fintype W] (K : Kernel W)

theorem g_nonneg (n : ℕ) (x : W) : 0 ≤ K.g n x := by
  induction n generalizing x with
  | zero => simp [g]
  | succ n ih =>
    rw [g]
    apply expect_nonneg
    intro y _
    exact mul_nonneg (by linarith [(abs_le.mp (K.bound x y)).1]) (ih y)

theorem mu_nonneg (n : ℕ) : 0 ≤ K.mu n :=
  expect_nonneg (fun x _ => K.g_nonneg _ x)

theorem g_le (n : ℕ) (x : W) : K.g (n+1) x ≤ 2 * K.mu n := by
  unfold mu avg
  rw [g, mul_expect]
  apply expect_le_expect
  intro y _
  exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (K.bound x y)).2]) (K.g_nonneg n y)

theorem leg_nonneg (j : ℕ) (b : Bool) (x : W) : 0 ≤ K.leg j b x := by
  apply expect_nonneg
  intro y _
  refine mul_nonneg ?_ (K.g_nonneg j y)
  split <;> linarith [(abs_le.mp (K.bound x y)).1, (abs_le.mp (K.bound y x)).1]

theorem g_succ_eq (n : ℕ) (x : W) : K.g (n+1) x = K.mu n + K.op (K.g n) x := by
  rw [g]
  simp only [A, add_mul, one_mul, expect_add_distrib, mu, avg, op]

private theorem ip_h (n : ℕ) : ip K.d (K.h n) = ip K.d (K.g n) := by
  simp only [ip, h, mul_sub, expect_sub_distrib, ← expect_mul]
  change _ - avg K.d * _ = _
  rw [K.avg_d, zero_mul, sub_zero]

variable [Nonempty W]

theorem mu_zero : K.mu 0 = 1 := by rw [mu, g, avg_const]
theorem h_zero : K.h 0 = 0 := by
  ext
  simp only [h, g, K.mu_zero, sub_self, Pi.zero_apply]

theorem mu_succ (n : ℕ) : K.mu (n+1) = K.mu n - ip K.d (K.h n) := by
  rw [K.ip_h]
  change (𝔼 x, K.g (n+1) x) = _
  simp only [K.g_succ_eq, expect_add_distrib, Fintype.expect_const]
  change _ + avg (K.op _) = _
  rw [K.avg_op, sub_eq_add_neg]

private theorem T_h (n : ℕ) (x : W) :
    K.T (K.h n) x = K.op (K.g n) x - K.d x * K.mu n + ip K.d (K.h n) := by
  have avg_h : (𝔼 y, K.h n y) = 0 := by
    simp only [h, expect_sub_distrib, Fintype.expect_const]
    exact sub_self (K.mu n)
  have op_h : K.op (K.h n) x = K.op (K.g n) x - K.d x * K.mu n := by
    simp only [op, h, mul_sub, expect_sub_distrib, ← expect_mul, d]
  rw [← op_h]
  simp only [T, add_mul, sub_mul, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, avg_h, mul_zero, sub_zero, op, ip]

theorem h_succ (n : ℕ) : K.h (n+1) = K.mu n • K.d + K.T (K.h n) := by
  ext x
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, K.T_h]
  change K.g (n+1) x - K.mu (n+1) = _
  rw [K.g_succ_eq, K.mu_succ]
  ring

private def P (n : ℕ) : ℝ :=
  K.mu n ^ 2 + sq (K.h n) - 2 * K.mu n * ip K.d (K.h n)

private theorem P_lower (n : ℕ) : K.mu (n+1) ^ 2 ≤ K.P n := by
  have h : ip K.d (K.h n) ^ 2 ≤ K.s * sq (K.h n) := ip_sq_le _ _
  rw [K.mu_succ, P]
  linarith [mul_le_of_le_one_left (sq_nonneg (K.h n)) (show K.s ≤ 1 by linarith [K.s_le])]

private theorem P_succ (n : ℕ) : K.P (n+1) ≤ (1-K.s) * K.P n := by
  let H := sq (K.h n)
  let U := sq (K.T (K.h n))
  let r := ip K.d (K.h n)
  let b := ip K.d (K.T (K.h n))
  have h0 : U ≤ (1/2 - K.s) * H := K.T_sq_le _
  have h1 : 0 ≤ (1-3*K.s) * H := mul_nonneg (by linarith [K.s_le]) (sq_nonneg _)
  have h2 : 0 ≤ K.s * H - r^2 := sub_nonneg.mpr (ip_sq_le _ _)
  have h3 : 2*b^2 ≤ K.s * H - r^2 :=
    (K.wedge_bound K.d (K.h n)).trans
      (mul_le_of_le_one_left h2 (by linarith [K.s_nonneg]))
  have h4 : 0 ≤ (r - 2*b)^2 := _root_.sq_nonneg _
  have e : K.P (n+1) = (1-K.s) * (K.mu n-r)^2 + U + 2 * r * b + K.s * r^2 := by
    rw [P, K.mu_succ, K.h_succ, sq_add, sq_smul, ip_smul_left, ip_add_right, ip_smul_right, ip_self]
    unfold U r b s
    ring
  rw [e]
  change _ ≤ (1-K.s) * (K.mu n ^ 2 + H - 2 * K.mu n * r)
  linarith only [h0, h1, h2, h3, h4]

private theorem P_bound (n : ℕ) : K.P n ≤ (K.rho^2)^n := by
  induction n with
  | zero =>
    simp only [P, K.mu_zero, K.h_zero, pow_zero, sq, ip, Pi.zero_apply,
      mul_zero, expect_const_zero, add_zero, sub_zero, one_pow, le_refl]
  | succ n ih =>
    rw [pow_succ' _ n, K.rho_sq]
    rw [K.rho_sq] at ih
    exact (K.P_succ n).trans (mul_le_mul_of_nonneg_left ih (by linarith [K.s_le]))

theorem mu_le (n : ℕ) : K.mu (n+1) ≤ K.rho ^ n := by
  have e := (K.P_lower n).trans (K.P_bound n)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at e
  exact le_of_sq_le_sq e (pow_nonneg K.rho_pos.le _)

end Spider.Kernel
