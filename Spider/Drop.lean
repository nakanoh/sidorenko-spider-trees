module

public import Spider.VarMass

/-!
# One-sided variation of fourth-root scaled means

In blocks of four successive moments, only the first can contribute to a decrease.
Summing the resulting geometric majorant gives the constant 16/5.
-/

@[expose] public section
noncomputable section
open Finset
namespace Spider.Kernel

variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

/- These are iterates of the transpose, absorbing the sign each time
the operator is transferred to the other side of the inner product. -/
private def testVec : ℕ → W → ℝ
  | 0 => K.d
  | r+1 => (-1 : ℝ) • K.B (testVec r)

omit [Nonempty W] in
private theorem test_step (r : ℕ) (f : W → ℝ) :
    ip (K.testVec r) (K.B f) = ip (K.testVec (r+1)) f := by
  rw [testVec, ip_smul_left, K.B_skew, neg_one_mul]

omit [Nonempty W] in
private theorem move_test (k j i : ℕ) :
    ip (K.testVec (k+j)) (K.testVec i) =
      (-1 : ℝ)^k * ip (K.testVec j) (K.testVec (k+i)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have e := ih (i+1)
    rw [show k + (i + 1) = (k+i).succ by omega] at e
    rw [Nat.succ_add, Nat.succ_add k i, ← K.test_step, pow_succ]
    rw [testVec, ip_smul_right] at e
    linarith

private theorem pos_test (k : ℕ) :
    max (ip (K.testVec (4*k)) K.d) 0 ≤ (1/4)^k * K.s := by
  rw [show 4*k = 2*k+2*k by omega, show K.d = K.testVec 0 from rfl,
    K.move_test, add_zero, ip_self, pow_mul]
  norm_num
  refine ⟨?_, K.s_nonneg⟩
  induction k with
  | zero => simp [testVec, s]
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k+1+1 by omega, pow_succ]
    have h (n : ℕ) : sq (K.testVec (n+1)) ≤ sq (K.testVec n) / 2 := by
      rw [testVec, sq_smul]
      linarith [K.B_sq (K.testVec n)]
    linarith [h (2*k+1), h (2*k)]

omit [Nonempty W] in
private theorem odd_test (k : ℕ) : max (ip (K.testVec (2*k+1)) K.d) 0 = 0 := by
  rw [show 2*k+1 = k+(k+1) by omega, show K.d = K.testVec 0 from rfl, K.move_test,
    add_zero, ← K.test_step, K.B_ortho, mul_zero, max_self]

omit [Nonempty W] in
private theorem neg_test (k : ℕ) : max (ip (K.testVec (4*k+2)) K.d) 0 = 0 := by
  rw [show 4*k+2 = (2*k+1)+(2*k+1) by omega, show K.d = K.testVec 0 from rfl,
    K.move_test, add_zero, ip_self, pow_succ, pow_mul]
  norm_num
  exact sq_nonneg _

private def posSum (n r : ℕ) :=
  ∑ i ∈ range n, max (ip (K.testVec r) (K.v i)) 0

omit [Nonempty W] in
private theorem posSum_mono (n r : ℕ) : K.posSum n r ≤ K.posSum (n+1) r := by
  rw [posSum, posSum, sum_range_succ]
  exact le_add_of_nonneg_right (le_max_right _ _)

private theorem posSum_step (hs : 0 < K.s) (n r : ℕ) :
    K.posSum (n+1) r ≤
      max (ip (K.testVec r) K.d) 0 * (∑' j, K.a j) + K.posSum n (r+1) := by
  unfold posSum
  rw [sum_range_succ', K.v_zero, show ip (K.testVec r) 0 = 0 by simp [ip],
    max_self, add_zero]
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left
      ((K.a_summable hs).sum_le_tsum (range n) fun i _ => K.a_nonneg i)
      (le_max_right _ _)) _)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [K.v_succ, ip_add_right, ip_smul_right, K.test_step,
    max_mul_of_nonneg _ _ (K.a_nonneg i), zero_mul, mul_comm (K.a i)]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

private theorem posSum_bound (hs : 0 < K.s) (n : ℕ) (k : ℕ) :
    K.posSum n (4*k) ≤ 4/3 * ((1/4)^k * K.s) * (∑' j, K.a j) := by
  have hp : 0 ≤ ∑' j, K.a j := tsum_nonneg K.a_nonneg
  induction n generalizing k with
  | zero =>
    simp only [posSum, range_zero, sum_empty]
    positivity
  | succ n ih =>
    have h1 : K.posSum n (4*k+1) ≤ K.posSum n (4*k+2) := by
      have h := (K.posSum_mono n (4*k+1)).trans (K.posSum_step hs n (4*k+1))
      rw [show 4*k+1 = 2*(2*k)+1 by omega, K.odd_test, zero_mul, zero_add] at h
      simpa [← mul_assoc] using h
    have h2 : K.posSum n (4*k+2) ≤ K.posSum n (4*k+3) := by
      have h := (K.posSum_mono n (4*k+2)).trans (K.posSum_step hs n (4*k+2))
      rw [K.neg_test, zero_mul, zero_add] at h
      exact h
    have h3 : K.posSum n (4*k+3) ≤ K.posSum n (4*(k+1)) := by
      have h := (K.posSum_mono n (4*k+3)).trans (K.posSum_step hs n (4*k+3))
      rw [show 4*k+3+1 = 4*(k+1) by omega, show 4*k+3 = 2*(2*k+1)+1 by omega,
        K.odd_test, zero_mul, zero_add] at h
      rw [show 2*(2*k+1)+1 = 4*k+3 by omega] at h
      exact h
    have ht := h1.trans (h2.trans (h3.trans (ih (k+1))))
    rw [pow_succ] at ht
    linarith [K.posSum_step hs n (4*k), mul_le_mul_of_nonneg_right (K.pos_test k) hp]

/-- Any finite prefix of decreases of the renormalized path means. -/
theorem drop_sum_le (n : ℕ) :
    (∑ i ∈ range n, max (K.a i - K.a (i+1)) 0) ≤ 16/5 := by
  have hl := K.lam_pos
  apply le_of_mul_le_mul_left _ (pow_pos hl 2)
  calc
    _ ≤ K.posSum n 0 := by
      rw [mul_sum, posSum]
      apply sum_le_sum
      intro i _
      rw [mul_max_of_nonneg _ _ (pow_pos hl 2).le, mul_zero, testVec]
      refine max_le_max ?_ le_rfl
      have e : K.lam ^ 2 * (K.a i - K.a (i+1)) =
          ip K.d (K.v i) - K.lam * (1 - K.lam) * K.a i := by
        rw [K.a_succ]
        field_simp
        ring
      rw [e]
      exact sub_le_self _ (mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr K.lam_le_one))
        (K.a_nonneg i))
    _ ≤ _ := by
      rcases K.s_nonneg.eq_or_lt with h | h
      · have e : K.posSum n 0 = 0 := by
          apply sum_eq_zero
          intro i _
          rw [testVec]
          have hh := ip_sq_le K.d (K.v i)
          rw [show sq K.d = 0 from h.symm, zero_mul] at hh
          have hz : ip K.d (K.v i) = 0 := by nlinarith
          rw [hz, max_self]
        rw [e]
        positivity
      · have ht := K.posSum_bound h n 0
        rw [pow_zero, one_mul] at ht
        linarith [K.mass_le h]

theorem drop_summable : Summable (fun i => max (K.a i - K.a (i+1)) 0) :=
  summable_of_sum_range_le (fun _ => le_max_right _ _) K.drop_sum_le

theorem drop_tsum_le : (∑' i, max (K.a i - K.a (i+1)) 0) ≤ 16/5 :=
  Real.tsum_le_of_sum_range_le (fun _ => le_max_right _ _) K.drop_sum_le

end Spider.Kernel
