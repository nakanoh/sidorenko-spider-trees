module

public import Spider.Normalize

/-! The first two centered factors pay a variance bound. Remaining
uncentered factors cost at most two apiece. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Spider

lemma outward_cons (n : ℕ) (l : List ℕ) :
    outward (n :: l) = (n - 1, true) :: outward l := rfl

lemma outward_edges (l : List ℕ) (h : ∀ n ∈ l, 0 < n) : edges (outward l) = l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.forall_mem_cons] at h
    rw [outward_cons, edges_cons, ih h.2, List.sum_cons, Nat.sub_add_cancel h.1]

variable {W : Type*} [Fintype W] [Nonempty W]

lemma two_centered (f g t : W → ℝ) {V C : ℝ}
    (hf : sq f ≤ V) (hg : sq g ≤ V) (hn : ∀ x, 0 ≤ t x) (ht : ∀ x, t x ≤ C) :
    avg (f * (g * t)) ≤ V * C := by
  have hC : 0 ≤ C := (hn (Classical.arbitrary W)).trans (ht _)
  have e : avg (f * (g * t)) ≤ avg ((C / 2) • (f * f + g * g)) := by
    apply avg_mono
    intro x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    nlinarith only [mul_nonneg (_root_.sq_nonneg (f x - g x)) (hn x),
      mul_nonneg (add_nonneg (_root_.sq_nonneg (f x)) (_root_.sq_nonneg (g x)))
        (sub_nonneg.mpr (ht x))]
  rw [avg_smul, avg_add, avg_ip f f, avg_ip g g, ip_self, ip_self] at e
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hf hg) hC]

namespace Kernel
variable (K : Kernel W)

lemma rho_scaled_le (j : ℕ) (x : W) : K.scaled K.rho j true x ≤ 2 := by
  rw [K.scaled_true, Pi.smul_apply, smul_eq_mul]
  have hp := K.rho_pos
  have em : K.rho * K.mu j ≤ K.rho ^ j := by
    cases j with
    | zero => simpa [K.mu_zero] using K.rho_le_one
    | succ j =>
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (K.mu_le _) hp.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (K.g_le j x) hp.le]

lemma rho_product_le (l : List ℕ) (x : W) : K.product K.rho (outward l) x ≤ 2 ^ l.length := by
  induction l with
  | nil => simp [outward, product]
  | cons n l ih =>
    rw [outward_cons, product, Pi.mul_apply, List.length_cons, pow_succ']
    exact mul_le_mul (K.rho_scaled_le _ x) ih (K.product_nn K.rho_pos _ _) (by norm_num)

lemma cross (z : W → ℝ) (hz : avg z = 0) (hs : sq z ≤ 8/3 * K.s)
    (l : List ℕ) :
    avg (z * K.product K.rho (outward l)) ≤ (2 ^ l.length - 1) * (8/3 * K.s) := by
  induction l with
  | nil =>
    have e : z * K.product K.rho (outward []) = z := by ext; simp [outward, product]
    rw [e, hz]; simp
  | cons n l ih =>
    let f := K.scaled K.rho (n-1) true
    let t := K.product K.rho (outward l)
    have he : z * (f * t) =
        (avg f) • (z * t) + z * ((f - fun _ => avg f) * t) := by
      ext; simp; ring
    have hu := K.scaled_dev K.rho_pos K.rho_le_one le_rfl (n-1)
    have hb := two_centered z (f - fun _ => avg f) t hs hu
      (K.product_nn K.rho_pos _) (K.rho_product_le l)
    have hm : avg f ≤ 1 := K.scaled_mean K.rho_pos K.rho_le_one le_rfl _
    have hn : 0 ≤ avg f := avg_nn (K.scaled_nn K.rho_pos _ _)
    have hC : 0 ≤ ((2:ℝ) ^ l.length - 1) * (8/3 * K.s) :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by have := K.s_nonneg; positivity)
    rw [outward_cons, product, he, avg_add, avg_smul]
    have ht : avg f * avg (z * t) ≤ 1 * ((2 ^ l.length - 1) * (8/3 * K.s)) :=
      (mul_le_mul_of_nonneg_left ih hn).trans (mul_le_mul_of_nonneg_right hm hC)
    rw [List.length_cons, pow_succ]
    nlinarith only [hb, ht]

lemma outward_mean (l : List ℕ) :
    avg (K.product K.rho (outward l)) ≤ 1 + (2 ^ l.length - l.length - 1) * (8/3 * K.s) := by
  induction l with
  | nil => simp [outward, product, avg_const]
  | cons n l ih =>
    let f := K.scaled K.rho (n-1) true
    let t := K.product K.rho (outward l)
    have he : f * t = (avg f) • t + (f - fun _ => avg f) * t := by
      ext; simp; ring
    have hc := K.cross _ (avg_shift f) (K.scaled_dev K.rho_pos K.rho_le_one le_rfl (n-1)) l
    have hm : avg f ≤ 1 := K.scaled_mean K.rho_pos K.rho_le_one le_rfl _
    have hn : 0 ≤ avg t := avg_nn (K.product_nn K.rho_pos _)
    rw [outward_cons, product, he, avg_add, avg_smul, List.length_cons, pow_succ, Nat.cast_add,
      Nat.cast_one]
    nlinarith only [ih, hc, mul_le_mul_of_nonneg_right hm hn]

theorem outward_bound (l : List ℕ) (hp : ∀ n ∈ l, 0 < n) (hk : 4 ≤ l.length)
    (hc : 16 * (2 ^ l.length - l.length - 1) ≤ 3 * (l.sum - 2 * l.length)) :
    avg (K.legs (outward l)) ≤ 1 := by
  have strict (n : ℕ) (hn : 4 ≤ n) : n + 1 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  have hlt := strict l.length hk
  have ht : 2 * l.length ≤ l.sum := by omega
  have len : (outward l).length = l.length := by simp [outward]
  apply K.absorb (c := (2 ^ l.length - (l.length : ℝ) - 1) * (8/3))
    K.rho_pos (by decide : 0 < 2) K.rho_sq
  · rwa [len, outward_edges l hp]
  · rw [len, outward_edges l hp]
    have ho : (16 : ℝ) * ↑(2 ^ l.length - l.length - 1 : ℕ) ≤
        3 * ↑(l.sum - 2 * l.length) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ l.length - l.length),
      Nat.cast_sub (by omega : l.length ≤ 2 ^ l.length), Nat.cast_pow] at ho
    norm_num at ho ⊢
    linarith
  · apply (K.outward_mean l).trans
    apply le_trans _ (Real.add_one_le_exp _)
    exact le_of_eq (by ring)

end Kernel
end Spider
