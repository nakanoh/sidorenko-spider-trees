module

public import Spider.Variance
public import Spider.Patterns

/-! Uniform normalization of an entire list of legs. A length-one leg
contributes a positive power of the base. We avoid truncated negative exponents. -/
@[expose] public section
noncomputable section

open Finset Real
open scoped BigOperators
namespace Spider
variable {W : Type*} [Fintype W] [Nonempty W]

omit [Nonempty W] in
lemma avg_mono {f g : W → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  expect_le_expect (fun i _ => h i)

omit [Nonempty W] in
lemma avg_nn {f : W → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  expect_nonneg (fun x _ => h x)

omit [Nonempty W] in
lemma avg_ip (f g : W → ℝ) : avg (f * g) = ip f g := rfl

lemma avg_shift (f : W → ℝ) : avg (f - fun _ => avg f) = 0 := by
  rw [avg_sub, avg_const, sub_self]

lemma edges_cons (j : ℕ) (b : Bool) (l : List (ℕ × Bool)) :
    edges ((j,b) :: l) = j + 1 + edges l := by simp [edges]

namespace Kernel
variable (K : Kernel W)

def scaled (r : ℝ) (j : ℕ) (b : Bool) : W → ℝ := (r / r ^ j) • K.leg j b

def product (r : ℝ) : List (ℕ × Bool) → W → ℝ
  | [] => fun _ => 1
  | (j,b) :: l => K.scaled r j b * product r l

omit [Nonempty W] in
lemma scaled_nn {r : ℝ} (hr : 0 < r) (j : ℕ) (b : Bool) (x : W) :
    0 ≤ K.scaled r j b x :=
  mul_nonneg (by positivity : 0 ≤ r / r ^ j) (K.leg_nonneg j b x)

omit [Nonempty W] in
lemma product_nn {r : ℝ} (hr : 0 < r) (l : List (ℕ × Bool)) (x : W) :
    0 ≤ K.product r l x := by
  induction l with
  | nil => exact zero_le_one
  | cons p l ih =>
    obtain ⟨j,b⟩ := p
    exact mul_nonneg (K.scaled_nn hr j b x) ih

omit [Nonempty W] in
lemma product_eq {r : ℝ} (hr : 0 < r) (l : List (ℕ × Bool)) :
    K.product r l = (r ^ (2 * l.length) / r ^ edges l) • K.legs l := by
  induction l with
  | nil => simp [product, edges, legs]
  | cons p l ih =>
    obtain ⟨j,b⟩ := p
    funext x
    simp only [product, scaled, ih, legs, edges_cons, List.length_cons, mul_add, mul_one,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_add, pow_one]
    field_simp

omit [Nonempty W] in
/-- Absorb the exponential product estimate using the decay of the path means. -/
lemma absorb {r c : ℝ} {p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (heq : r ^ p = 1 - K.s) (l : List (ℕ × Bool))
    (hlen : 2 * l.length ≤ edges l)
    (hc : (p : ℝ) * c ≤ ↑(edges l - 2 * l.length))
    (h : avg (K.product r l) ≤ exp (c * K.s)) : avg (K.legs l) ≤ 1 := by
  let m := edges l - 2 * l.length
  have e : r ^ (2 * l.length) / r ^ edges l = (r ^ m)⁻¹ := by
    have E : r ^ edges l = r ^ m * r ^ (2 * l.length) := by
      rw [← pow_add, Nat.sub_add_cancel hlen]
    rw [E]
    field_simp
  rw [product_eq K hr, avg_smul, e, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at h
  apply h.trans
  apply le_of_pow_le_pow_left₀ hp.ne' zero_le_one
  rw [one_pow, mul_pow, pow_right_comm r m p, heq]
  have h1 := Real.add_one_le_exp (-K.s)
  have h2 : 1 - K.s ≤ exp (-K.s) := by linarith
  have h3 : 0 ≤ 1 - K.s := by rw [← heq]; positivity
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 m) (by positivity :
    0 ≤ exp (c * K.s) ^ p)).trans
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  change (p : ℝ) * c ≤ (m : ℝ) at hc
  nlinarith [mul_le_mul_of_nonneg_right hc K.s_nonneg]

omit [Nonempty W] in
lemma scaled_true (r : ℝ) (j : ℕ) :
    K.scaled r j true = (r / r ^ j) • K.g (j+1) := by
  simp [scaled, leg, g, A, funext_iff]

lemma scaled_mean {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hl : K.rho ≤ r) (j : ℕ) :
    avg (K.scaled r j true) ≤ 1 := by
  rw [K.scaled_true, avg_smul]
  change r / r ^ j * K.mu (j+1) ≤ 1
  have h := (K.mu_le j).trans (pow_le_pow_left₀ K.rho_pos.le hl j)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r / r ^ j)).trans ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  exact hr1

lemma scaled_dev {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hl : K.rho ≤ r) (j : ℕ) :
    sq (K.scaled r j true - fun _ => avg (K.scaled r j true)) ≤ 8/3 * K.s := by
  rw [K.scaled_true, avg_smul]
  have eq : (r / r ^ j) • K.g (j + 1) - (fun _ => r / r ^ j * avg (K.g (j + 1))) =
      (r / r ^ j) • K.h (j+1) := by
    funext x
    simp [h, mu, mul_sub]
  rw [eq, sq_smul]
  have hp := K.rho_pos
  cases j with
  | zero =>
    have hd : K.h 1 = K.d := by
      rw [K.h_succ, K.h_zero, K.mu_zero, one_smul]
      have hz : K.T 0 = 0 := by ext; simp [T]
      rw [hz, add_zero]
    rw [hd, pow_zero, div_one, ← show K.s = sq K.d from rfl]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr1 2) K.s_nonneg,
      K.s_nonneg]
  | succ j =>
    have hh := K.variance (j+1)
    rw [sq_smul] at hh
    have hh' : r / r ^ (j+1) ≤ K.rho / K.rho ^ (j+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, pow_succ]
      have ht := pow_le_pow_left₀ hp.le hl j
      nlinarith only [mul_le_mul_of_nonneg_left ht (mul_pos hp hr).le]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh' 2)
      (sq_nonneg _)) hh

end Kernel
end Spider
