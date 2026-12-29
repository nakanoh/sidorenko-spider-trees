module

public import Spider.Base

/-!
# Finite averages and the skew kernel

All inner products in this file use the uniform probability measure. The
skew estimate is Cauchy–Schwarz applied to an alternating tensor.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
namespace Spider
variable {W : Type*} [Fintype W]

private theorem wedge_sq (u v : W → ℝ) :
    (𝔼 x, 𝔼 y, (u x * v y - u y * v x) ^ 2) =
      2 * ((𝔼 x, u x ^ 2) * (𝔼 x, v x ^ 2) - (𝔼 x, u x * v x) ^ 2) := by
  have e (x y : W) : (u x * v y - u y * v x) ^ 2 =
      u x ^ 2 * v y ^ 2 + v x ^ 2 * u y ^ 2 - 2 * (u x * v x * (u y * v y)) := by ring
  simp only [e, expect_sub_distrib, expect_add_distrib, ← mul_expect, ← expect_mul]
  ring

private theorem skew_square (K : W → W → ℝ) (hk : ∀ x y, K x y = -K y x) (u v : W → ℝ) :
    2 * (𝔼 x, u x * (𝔼 y, K x y * v y)) ^ 2 ≤
    (𝔼 x, 𝔼 y, K x y ^ 2) * ((𝔼 x, u x ^ 2) * (𝔼 x, v x ^ 2) - (𝔼 x, u x * v x) ^ 2) := by
  let F := fun x y => K x y * (u x * v y - u y * v x)
  have e (x y : W) : F x y = u x * (K x y * v y) + u y * (K y x * v x) := by
    unfold F
    rw [hk y x]
    ring
  have ea : (𝔼 x, 𝔼 y, F x y) = 2 * (𝔼 x, u x * (𝔼 y, K x y * v y)) := by
    simp only [e, expect_add_distrib, ← mul_expect]
    rw [expect_comm _ _ (fun x y => u y * (K y x * v x))]
    simp only [← mul_expect, two_mul]
  have h := expect_mul_sq_le_sq_mul_sq (univ ×ˢ univ)
    (fun p : W × W => K p.1 p.2) (fun p => u p.1 * v p.2 - u p.2 * v p.1)
  simp only [expect_product] at h
  unfold F at ea
  rw [ea, wedge_sq] at h
  linarith

theorem avg_add (f g : W → ℝ) : avg (f + g) = avg f + avg g := expect_add_distrib _ _ _
theorem avg_sub (f g : W → ℝ) : avg (f - g) = avg f - avg g := expect_sub_distrib _ _ _
theorem avg_smul (c : ℝ) (f : W → ℝ) : avg (c • f) = c * avg f := (mul_expect _ _ _).symm
theorem avg_const [Nonempty W] (c : ℝ) : avg (fun _ : W => c) = c := Fintype.expect_const _
theorem ip_add_left (f g h : W → ℝ) : ip (f + g) h = ip f h + ip g h := by
  simp only [ip, Pi.add_apply, add_mul, expect_add_distrib]
theorem ip_add_right (f g h : W → ℝ) : ip f (g + h) = ip f g + ip f h := by
  simp only [ip, Pi.add_apply, mul_add, expect_add_distrib]
theorem ip_sub_left (f g h : W → ℝ) : ip (f - g) h = ip f h - ip g h := by
  simp only [ip, Pi.sub_apply, sub_mul, expect_sub_distrib]
theorem ip_sub_right (f g h : W → ℝ) : ip f (g - h) = ip f g - ip f h := by
  simp only [ip, Pi.sub_apply, mul_sub, expect_sub_distrib]
theorem ip_smul_left (c : ℝ) (f g : W → ℝ) : ip (c • f) g = c * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_expect]
theorem ip_smul_right (c : ℝ) (f g : W → ℝ) : ip f (c • g) = c * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_expect]
theorem ip_comm (f g : W → ℝ) : ip f g = ip g f := by simp only [ip, mul_comm]
theorem ip_self (f : W → ℝ) : ip f f = sq f := rfl
theorem sq_eq (f : W → ℝ) : sq f = 𝔼 x, f x ^ 2 := by simp only [sq, ip, pow_two]
theorem ip_sq_le (f g : W → ℝ) : ip f g ^ 2 ≤ sq f * sq g := by
  rw [sq_eq, sq_eq]
  exact expect_mul_sq_le_sq_mul_sq _ _ _
theorem sq_nonneg (f : W → ℝ) : 0 ≤ sq f := by
  rw [sq_eq]
  exact expect_nonneg (fun _ _ => _root_.sq_nonneg _)
theorem sq_add (f g : W → ℝ) : sq (f+g) = sq f + 2 * ip f g + sq g := by
  rw [← ip_self, ip_add_left, ip_add_right, ip_add_right, ip_comm g f, ip_self, ip_self]
  ring
theorem sq_sub (f g : W → ℝ) : sq (f-g) = sq f - 2 * ip f g + sq g := by
  rw [← ip_self, ip_sub_left, ip_sub_right, ip_sub_right, ip_comm g f, ip_self, ip_self]
  ring
theorem sq_smul (c : ℝ) (f : W → ℝ) : sq (c • f) = c ^ 2 * sq f := by
  rw [← ip_self, ip_smul_left, ip_smul_right, ip_self]
  ring

namespace Kernel
variable (K : Kernel W)
theorem s_nonneg : 0 ≤ K.s := Spider.sq_nonneg _
theorem op_add (f g : W → ℝ) : K.op (f + g) = K.op f + K.op g := by
  ext
  simp only [op, Pi.add_apply, mul_add, expect_add_distrib]
theorem op_sub (f g : W → ℝ) : K.op (f - g) = K.op f - K.op g := by
  ext
  simp only [op, Pi.sub_apply, mul_sub, expect_sub_distrib]
theorem T_add (f g : W → ℝ) : K.T (f + g) = K.T f + K.T g := by
  ext
  simp only [T, Pi.add_apply, mul_add, expect_add_distrib]
theorem T_sub (f g : W → ℝ) : K.T (f - g) = K.T f - K.T g := by
  ext
  simp only [T, Pi.sub_apply, mul_sub, expect_sub_distrib]
theorem op_smul (c : ℝ) (f : W → ℝ) : K.op (c • f) = c • K.op f := by
  ext
  simp only [op, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_expect]
theorem T_smul (c : ℝ) (f : W → ℝ) : K.T (c • f) = c • K.T f := by
  ext
  simp only [T, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_expect]
theorem column (y : W) : (𝔼 x, K.S x y) = - K.d y := by
  unfold d
  rw [← expect_neg_distrib]
  exact expect_congr rfl (fun x _ => K.skew x y)
theorem avg_d : avg K.d = 0 := by
  have e : avg K.d = -avg K.d := by
    unfold avg
    conv_lhs => unfold d
    rw [expect_comm]
    simp only [K.column, expect_neg_distrib]
  linarith
theorem avg_op (f : W → ℝ) : avg (K.op f) = -ip K.d f := by
  unfold avg op ip
  rw [expect_comm]
  simp only [← expect_mul, K.column, neg_mul, expect_neg_distrib]
theorem row_sq_le [Nonempty W] (x : W) : (𝔼 y, K.S x y ^ 2) ≤ 1 := by
  apply expect_le univ_nonempty
  intro y _
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (K.bound x y) 2
theorem op_sq_le [Nonempty W] (f : W → ℝ) (x : W) : K.op f x ^ 2 ≤ sq f := by
  have h := expect_mul_sq_le_sq_mul_sq univ (K.S x) f
  rw [← sq_eq f] at h
  exact h.trans (mul_le_of_le_one_left (Spider.sq_nonneg _) (K.row_sq_le _))

private theorem tflip (x y : W) : K.S x y - K.d x + K.d y = -(K.S y x - K.d y + K.d x) := by
  rw [K.skew x y]
  ring
theorem T_skew (f g : W → ℝ) : ip f (K.T g) = -ip (K.T f) g := by
  unfold ip T
  simp only [mul_expect, expect_mul, ← expect_neg_distrib]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  rw [K.tflip y x]
  ring

variable [Nonempty W]

omit [Fintype W] [Nonempty W] in
private theorem tri (x y z : W) :
    0 ≤ 1 + K.S x y * K.S y z + K.S y z * K.S z x + K.S z x * K.S x y := by
  have a := abs_le.mp (K.bound x y)
  have b := abs_le.mp (K.bound y z)
  have c := abs_le.mp (K.bound z x)
  have p := mul_nonneg (mul_nonneg (show 0 ≤ 1 + K.S x y by linarith)
    (show 0 ≤ 1 + K.S y z by linarith)) (show 0 ≤ 1 + K.S z x by linarith)
  have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2)) (sub_nonneg.mpr c.2)
  linarith

omit [Nonempty W] in
private theorem cycle : (𝔼 x, 𝔼 y, K.S x y * K.d y) = -K.s := K.avg_op K.d

theorem s_le : K.s ≤ 1/3 := by
  have p : 0 ≤ (𝔼 x, 𝔼 y, 𝔼 z,
      (1 + K.S x y * K.S y z + K.S y z * K.S z x + K.S z x * K.S x y)) :=
    expect_nonneg fun x _ => expect_nonneg fun y _ => expect_nonneg fun z _ => K.tri x y z
  have a : (𝔼 x, 𝔼 y, 𝔼 z, K.S x y * K.S y z) = -K.s := by
    simp only [← mul_expect]
    exact K.cycle
  have b : (𝔼 x, 𝔼 y, 𝔼 z, K.S y z * K.S z x) = -K.s := by
    rw [expect_comm]
    refine Eq.trans ?_ a
    exact expect_congr rfl fun y _ => expect_comm _ _ (fun x z => K.S y z * K.S z x)
  have c : (𝔼 x, 𝔼 y, 𝔼 z, K.S z x * K.S x y) = -K.s := by
    calc
      _ = (𝔼 x, 𝔼 z, 𝔼 y, K.S z x * K.S x y) :=
        expect_congr rfl fun x _ => expect_comm _ _ (fun y z => K.S z x * K.S x y)
      _ = -K.s := by
        rw [expect_comm]
        exact a
  simp only [expect_add_distrib, Fintype.expect_const, a, b, c] at p
  linarith

theorem rho_pos : 0 < K.rho := Real.sqrt_pos.mpr (by linarith [K.s_le])
theorem rho_sq : K.rho ^ 2 = 1 - K.s := Real.sq_sqrt (by linarith [K.s_le])
theorem rho_le_one : K.rho ≤ 1 := by nlinarith [K.rho_sq, K.s_nonneg]

private theorem centered_bound : (𝔼 x, 𝔼 y, (K.S x y - K.d x + K.d y) ^ 2) ≤ 1 - 2 * K.s := by
  have e (x y : W) : (K.S x y - K.d x + K.d y) ^ 2 =
      K.S x y ^ 2 + K.d x ^ 2 + K.d y ^ 2 - 2 * (K.d x * K.S x y)
        + 2 * (K.S x y * K.d y) - 2 * (K.d x * K.d y) := by ring
  have e1 : (𝔼 x, 𝔼 y, K.d x * K.S x y) = K.s := by
    simp only [← mul_expect]
    rfl
  have e2 : (𝔼 x, 𝔼 y, K.d x * K.d y) = 0 := by
    rw [← Fintype.expect_mul_expect]
    change avg K.d * avg K.d = _
    rw [K.avg_d, zero_mul]
  have e3 : (𝔼 x, K.d x ^ 2) = K.s := (sq_eq _).symm
  have h : (𝔼 x, 𝔼 y, K.S x y ^ 2) ≤ 1 := expect_le univ_nonempty fun x _ => K.row_sq_le x
  simp only [e, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← mul_expect _ _ (2 : ℝ), e1, K.cycle, e2, e3]
  linarith

theorem wedge_bound (u v : W → ℝ) :
    2 * ip u (K.T v) ^ 2 ≤ (1 - 2 * K.s) * (sq u * sq v - ip u v ^ 2) := by
  have h := skew_square _ K.tflip u v
  rw [← sq_eq u, ← sq_eq v] at h
  exact h.trans (mul_le_mul_of_nonneg_right K.centered_bound (sub_nonneg.mpr (ip_sq_le u v)))

theorem T_sq_le (f : W → ℝ) : sq (K.T f) ≤ (1/2 - K.s) * sq f := by
  have h := K.wedge_bound (K.T f) f
  rw [ip_self] at h
  have z := mul_nonneg (show 0 ≤ 1 - 2 * K.s by linarith [K.s_le])
    (_root_.sq_nonneg (ip (K.T f) f))
  by_cases hz : sq (K.T f) = 0
  · rw [hz]
    exact mul_nonneg (by linarith [K.s_le]) (sq_nonneg f)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz))
  linarith

end Kernel
end Spider
