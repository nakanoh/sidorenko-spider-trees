module

public import Spider.Normalize
public import Spider.VarMean

/-! Consecutive pairs of opposite first arcs cancel the degree term.
A final unpaired leg is kept as a nonnegative weight. -/
@[expose] public section
noncomputable section

open Finset Real
open scoped BigOperators
namespace Spider

lemma alternating_length (l : List ℕ) : (alternating l).length = l.length := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons n m l ih _ => simp [alternating, ih]

lemma alternating_edges (l : List ℕ) (h : ∀ n ∈ l, 0 < n) : edges (alternating l) = l.sum := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton n => simp [alternating, edges, Nat.sub_add_cancel (h n (by simp))]
  | cons_cons n m l ih _ =>
    simp only [List.forall_mem_cons] at h
    rw [alternating, edges_cons, edges_cons, ih h.2.2, List.sum_cons, List.sum_cons,
      Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2.1]

namespace Kernel
variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

lemma lam_ge_rho : K.rho ≤ K.lam := by
  nlinarith [K.lam_sq, K.lam_le_one, K.lam_pos]

lemma lam_mu (j : ℕ) : K.lam / K.lam ^ j * K.mu j ≤ 1 := by
  have hp := K.lam_pos
  cases j with
  | zero => simpa [K.mu_zero] using K.lam_le_one
  | succ n =>
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ', one_mul]
    exact mul_le_mul_of_nonneg_left ((K.mu_le n).trans
      (pow_le_pow_left₀ K.rho_pos.le K.lam_ge_rho n)) hp.le

omit [Nonempty W] in
lemma op_h_path (j : ℕ) (x : W) :
    K.op (K.h j) x = K.op (K.g j) x - K.d x * K.mu j := by
  simp only [op, h, mul_sub, expect_sub_distrib, d, ← expect_mul]

lemma scaled_bound (j : ℕ) (b : Bool) (x : W) :
    K.scaled K.lam j b x ≤ exp (if b then K.d x + K.op (K.v j) x
      else -(K.d x + K.op (K.v j) x)) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [K.v_eq, K.op_smul, Pi.smul_apply, smul_eq_mul, K.op_h_path, scaled, Pi.smul_apply,
    smul_eq_mul]
  have dl : -1 ≤ K.d x := by
    have e : avg (fun _ : W => (-1 : ℝ)) ≤ avg (K.S x) :=
      avg_mono fun y => (abs_le.mp (K.bound x y)).1
    rwa [avg_const] at e
  have du : K.d x ≤ 1 := expect_le univ_nonempty fun y _ => (abs_le.mp (K.bound x y)).2
  cases b
  · have e : K.leg j false x = K.mu j - K.op (K.g j) x := by
      simp only [leg, Bool.false_eq_true, ite_false, show ∀ y, K.S y x = -K.S x y from fun y => K.skew y x, ← sub_eq_add_neg,
        sub_mul, one_mul, expect_sub_distrib, mu, avg, op]
    rw [e, ite_eq_right (by decide)]
    nlinarith only [mul_le_mul_of_nonneg_right (K.lam_mu j) (sub_nonneg.mpr du)]
  · have e : K.leg j true x = K.mu j + K.op (K.g j) x := by
      simp only [leg, ite_true, add_mul, one_mul, expect_add_distrib, mu, avg, op]
    rw [e, ite_eq_left rfl]
    nlinarith only [mul_le_mul_of_nonneg_right (K.lam_mu j) (show 0 ≤ 1 + K.d x by linarith)]

lemma paired_pointwise (l t : List ℕ) (hl : Even l.length) (x : W) :
    K.product K.lam (alternating (l ++ t)) x ≤
    K.product K.lam (alternating t) x * exp (K.op (K.alt (l.map (· - 1))) x) := by
  induction l using List.twoStepInduction with
  | nil =>
    have e : K.op 0 x = 0 := by simp [op]
    simp [alt, e]
  | singleton n => simp at hl
  | cons_cons n m l ih _ =>
    have hh : Even l.length := by
      rw [Nat.even_iff] at hl ⊢
      simp only [List.length_cons] at hl
      omega
    simp only [List.cons_append, alternating, product, Pi.mul_apply,
      List.map_cons, alt, K.op_sub, Pi.sub_apply]
    apply le_trans (mul_le_mul (K.scaled_bound (n-1) true x)
      (mul_le_mul (K.scaled_bound (m-1) false x) (ih hh)
        (K.product_nn K.lam_pos _ x) (Real.exp_pos _).le)
      (mul_nonneg (K.scaled_nn K.lam_pos _ _ x) (K.product_nn K.lam_pos _ x))
      (Real.exp_pos _).le)
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show K.op (K.v (n - 1)) x - (K.op (K.v (m - 1)) x -
        K.op (K.alt (l.map (· - 1))) x) =
        (K.d x + K.op (K.v (n - 1)) x) + (-(K.d x + K.op (K.v (m - 1)) x)) +
        K.op (K.alt (l.map (· - 1))) x by ring]
    simp only [Real.exp_add]
    exact le_of_eq (by ring)

omit [Nonempty W] in
lemma op_avg_le {u : W → ℝ} (hu : sq u ≤ 64 * K.s) : avg (K.op u) ≤ 8 * K.s := by
  rw [K.avg_op]
  have e := ip_sq_le K.d u
  change ip K.d u ^ 2 ≤ K.s * sq u at e
  have hs := K.s_nonneg
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hu hs]

lemma ip_scaled_le {u : W → ℝ} (hu : sq u ≤ 64 * K.s) (j : ℕ) :
    ip (K.scaled K.lam j true) (K.op u) ≤ (64 / 3) * K.s := by
  let f := K.scaled K.lam j true
  let z := K.op u
  have hz : sq z ≤ 64 * K.s := by
    unfold sq ip
    apply expect_le univ_nonempty
    intro x _
    rw [← pow_two]
    exact (K.op_sq_le u x).trans hu
  have hm : avg f ≤ 1 := K.scaled_mean K.lam_pos K.lam_le_one K.lam_ge_rho _
  have hf : 0 ≤ avg f := avg_nn (K.scaled_nn K.lam_pos _ _)
  have hh := K.scaled_dev K.lam_pos K.lam_le_one K.lam_ge_rho j
  have hs := K.s_nonneg
  have he : ip (f - fun _ => avg f) z ≤ (40 / 3) * K.s := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    apply (ip_sq_le _ _).trans
    apply (mul_le_mul hh hz (sq_nonneg z) (by positivity)).trans
    nlinarith [_root_.sq_nonneg K.s]
  have h0 : ip (fun _ => avg f) z = avg f * avg z := (mul_expect _ _ _).symm
  have haz : avg f * avg z ≤ 1 * (8 * K.s) :=
    (mul_le_mul_of_nonneg_left (K.op_avg_le hu) hf).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [ip_sub_left, h0] at he
  change ip f z ≤ _
  linarith only [he, haz]

end Kernel
end Spider
