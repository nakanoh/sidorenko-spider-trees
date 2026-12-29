module

public import Spider.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A weighted secant bound

On a symmetric interval the line through the endpoint values of the
exponential has intercept $\cosh R$ and slope $\sinh R/R$. We bound both
by $\exp(R^2/2)$ before applying the moment estimates.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Spider

private lemma secant_pointwise {R z : ℝ} (hR : 0 < R) (hz : z ^ 2 ≤ R ^ 2) :
    exp z ≤ cosh R + sinh R / R * z := by
  have hz' := abs_le.mp ((sq_le_sq.mp hz).trans (abs_of_pos hR).le)
  let a := (R + z) / (2*R)
  let b := (R - z) / (2*R)
  have ha : 0 ≤ a := div_nonneg (by linarith [hz'.1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [hz'.2]) (by positivity)
  have e : a + b = 1 := by
    unfold a b
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ R) (Set.mem_univ (-R)) ha hb e
  simp only [smul_eq_mul] at h
  have ez : a * R + b * -R = z := by
    unfold a b
    field_simp
    ring
  rw [ez] at h
  refine h.trans_eq ?_
  rw [cosh_eq, sinh_eq]
  unfold a b
  field_simp
  ring

private lemma secant_slope {R : ℝ} (hR : 0 < R) :
    0 ≤ sinh R / R ∧ sinh R / R ≤ exp (R ^ 2 / 2) := by
  have hs : 0 ≤ sinh R := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  refine ⟨div_nonneg hs hR.le, (div_le_iff₀ hR).2 ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have e : exp (R ^ 2 / 2) ^ 2 = exp (R^2) := by
    rw [pow_two, ← exp_add, add_halves]
  have h := pow_le_pow_left₀ (cosh_pos R).le (cosh_le_exp_half_sq R) 2
  rw [e] at h
  rw [mul_pow, e]
  have q := add_one_le_exp (-(R^2))
  rw [exp_neg] at q
  have p := mul_le_mul_of_nonneg_right q (exp_pos (R^2)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at p
  linarith [cosh_sq_sub_sinh_sq R]

theorem secant_avg {W : Type*} [Fintype W] [Nonempty W] (y z : W → ℝ) {s b : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hy : ∀ x, 0 ≤ y x) (hm : avg y ≤ 1)
    (hz : ∀ x, z x ^ 2 ≤ 64 * s) (hip : ip y z ≤ b * s) :
    avg (fun x => y x * Real.exp (z x)) ≤ Real.exp ((32 + b) * s) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    have h0 (x : W) : z x = 0 := by nlinarith [hz x]
    simpa only [h0, mul_zero, exp_zero, mul_one] using hm
  let R := √(64 * s)
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have e : R ^ 2 = 64 * s := sq_sqrt (by positivity)
  have sl := secant_slope hR
  calc
    _ ≤ avg (fun x => y x * (cosh R + sinh R / R * z x)) := by
      apply expect_le_expect
      intro x _
      exact mul_le_mul_of_nonneg_left (secant_pointwise hR ((hz x).trans_eq e.symm)) (hy x)
    _ = avg y * cosh R + (sinh R / R) * ip y z := by
      simp only [avg, ip, mul_add, mul_left_comm _ (sinh R / R), expect_add_distrib,
        ← expect_mul, ← mul_expect]
    _ ≤ exp (R^2/2) * (b*s + 1) := by
      rw [mul_add, mul_one, add_comm (exp _ * _)]
      apply add_le_add
      · exact (mul_le_of_le_one_left (cosh_pos R).le hm).trans (cosh_le_exp_half_sq R)
      · exact (mul_le_mul_of_nonneg_left hip sl.1).trans
          (mul_le_mul_of_nonneg_right sl.2 (mul_nonneg hb hs))
    _ ≤ exp (R^2/2) * exp (b*s) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add, e]; congr 1; ring

end Spider
