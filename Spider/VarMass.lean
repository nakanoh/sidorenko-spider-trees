module

public import Spider.VarMean

/-!
# A quantitative bound on the series of means

Rather than introduce an inverse operator, we sum the recurrence for each
coordinate. Its sum satisfies the resolvent equation. Orthogonality controls
the squared norm on both sides.
-/

@[expose] public section
noncomputable section
open Finset
namespace Spider.Kernel

variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

theorem a_summable (hs : 0 < K.s) : Summable K.a := by
  have hl : K.lam < 1 := by
    apply lt_of_le_of_ne K.lam_le_one
    intro h
    have e := K.lam_pow_four
    rw [h, one_pow] at e
    linarith
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun n => K.a_nonneg (n+1)) K.a_le
    ((summable_geometric_of_lt_one K.lam_pos.le hl).div_const _)

private theorem v_summable (hs : 0 < K.s) (x : W) : Summable (fun n => K.v n x) := by
  have ha := K.a_summable hs
  rw [← summable_nat_add_iff 1]
  apply Summable.of_norm_bounded ((ha.mul_left 2).add
    (((summable_nat_add_iff 1).2 ha).mul_left K.lam))
  intro n
  have hl := K.lam_pos
  have hp : 0 < K.lam ^ n := by positivity
  rw [Real.norm_eq_abs, v, h, a, a, pow_succ]
  apply abs_le.2
  constructor
  · field_simp
    linarith [K.mu_nonneg n, K.g_nonneg (n+1) x]
  · field_simp
    linarith [K.g_le n x, K.mu_nonneg (n+1)]

omit [Nonempty W] in
private theorem hasSum_ip {f : ℕ → W → ℝ} {u : W → ℝ}
    (hf : ∀ y, HasSum (fun n => f n y) (u y)) (g : W → ℝ) :
    HasSum (fun n => ip g (f n)) (ip g u) := by
  simp only [ip, Fintype.expect_eq_sum_div_card]
  exact (hasSum_sum (s := univ) (f := fun y n => g y * f n y)
    (a := fun y => g y * u y) (fun y _ => (hf y).mul_left _)).div_const _

private theorem series_identities (hs : 0 < K.s) :
    ∃ w : W → ℝ, w = (∑' n, K.a n) • K.d + K.B w ∧
      ip K.d w = K.lam ^ 2 + K.lam * (1 - K.lam) * (∑' n, K.a n) := by
  let w := fun y => ∑' n, K.v n y
  have hv (y : W) : HasSum (fun n => K.v n y) (w y) := (K.v_summable hs y).hasSum
  have ha := (K.a_summable hs).hasSum
  refine ⟨w, ?_, ?_⟩
  · funext x
    have h1 := (hasSum_nat_add_iff' 1).2 (hv x)
    simp only [sum_range_one, K.v_zero, Pi.zero_apply, sub_zero] at h1
    have h2 : HasSum (fun n => K.B (K.v n) x) (K.B w x) :=
      (hasSum_ip hv (fun y => K.S x y - K.d x + K.d y)).div_const _
    simp only [K.v_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact h1.unique ((ha.mul_right (K.d x)).add h2)
  · have h1 := (hasSum_nat_add_iff' 1).2 ha
    simp only [sum_range_one, K.a_zero, K.a_succ] at h1
    have e := h1.unique ((ha.div_const K.lam).sub ((hasSum_ip hv K.d).div_const _))
    have hl := K.lam_pos
    field_simp at e
    linarith

theorem lam_drop : K.lam * (1 - K.lam) ≤ (1 / 4 + K.s / 8) * K.s := by
  have hp := K.lam_pos
  have hm := K.lam_le_one
  have hl : 1 ≤ K.lam + K.lam ^ 2 + K.lam ^ 3 := by
    have h : 1 - K.s ≤ K.lam ^ 2 := by
      rw [K.lam_sq]
      nlinarith [K.rho_sq, K.rho_pos, K.rho_le_one]
    nlinarith [K.s_le, show 0 ≤ K.lam ^ 3 by positivity]
  have h2 : 2 * (1 - K.lam) ≤ K.s := by
    nlinarith [K.lam_pow_four, mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hm)]
  have h3 : 4 * K.lam * (1 - K.lam) - K.s ≤ 2 * (1 - K.lam) ^ 2 := by
    have h4 : K.lam ^ 2 + 2 * K.lam - 1 ≤ 2 := by nlinarith
    nlinarith [K.lam_pow_four,
      mul_le_mul_of_nonneg_right h4 (_root_.sq_nonneg (1 - K.lam))]
  nlinarith [mul_self_le_mul_self (by linarith) h2]

private theorem resolvent {M : ℝ} (hM : 0 < M)
    {w : W → ℝ} (hw : w = M • K.d + K.B w) :
    (2 / 3 + 2 * K.s / 9) * K.s * M ≤ ip K.d w := by
  have e1 : M • K.d = w - K.B w := by exact eq_sub_of_add_eq hw.symm
  have e2 := congrArg (ip w) e1
  rw [ip_smul_right, ip_comm w, ip_sub_right, ip_self, K.B_ortho, sub_zero] at e2
  have e3 := congrArg sq e1
  rw [sq_smul, sq_sub, K.B_ortho, mul_zero, sub_zero] at e3
  change M ^ 2 * K.s = _ at e3
  have hp : 0 ≤ ip K.d w := nonneg_of_mul_nonneg_right (e2.symm ▸ sq_nonneg w) hM
  have h1 : K.s * M ≤ (3 - K.s) / 2 * ip K.d w := by
    apply le_of_mul_le_mul_left _ hM
    have hb := K.B_sharp w
    rw [← e2] at e3 hb
    linarith
  have h2 : (2 / 3 + 2 * K.s / 9) * ((3 - K.s) / 2) ≤ 1 := by
    nlinarith [_root_.sq_nonneg K.s]
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 2 / 3 + 2 * K.s / 9 by linarith [K.s_nonneg])
  linarith [mul_le_mul_of_nonneg_right h2 hp]

theorem mass_le (hs : 0 < K.s) : K.s * (∑' n, K.a n) ≤ 12 / 5 * K.lam ^ 2 := by
  have hM : 0 < ∑' n, K.a n :=
    (K.a_summable hs).tsum_pos K.a_nonneg 0 (by rw [K.a_zero]; exact zero_lt_one)
  obtain ⟨w, hw, he⟩ := K.series_identities hs
  have h := K.resolvent hM hw
  rw [he] at h
  nlinarith [mul_le_mul_of_nonneg_right K.lam_drop hM.le,
    mul_nonneg (_root_.sq_nonneg K.s) hM.le]

end Spider.Kernel
