module

public import Spider.VarCoeff

/-!
# Alternating sums of centered legs

Peeling off two coefficients at once gives an orthogonal pair d, B d
and a remainder acted on by B twice. Thus the finite recursion contracts
the norm of the remaining sum by a factor at most one half.
-/

@[expose] public section
noncomputable section
namespace Spider.Kernel

variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

private theorem pad_v (r i : ℕ) :
    pad K.v r i = pad K.a (r+1) i • K.d + K.B (pad K.v (r+1) i) := by
  by_cases h : r + 1 ≤ i
  · rw [pad, ite_eq_left (by omega : r ≤ i), pad, ite_eq_left h, pad, ite_eq_left h,
      show i-r = (i-(r+1))+1 by omega, K.v_succ]
  · have hv : pad K.v r i = 0 := by
      unfold pad
      split
      · rw [show i-r = 0 by omega, K.v_zero]
      · rfl
    rw [hv, pad, ite_eq_right h, pad, ite_eq_right h, K.B_zero, zero_smul, add_zero]

private theorem osc_v (r : ℕ) (l : List ℕ) :
    oscillation (pad K.v r) l =
      oscillation (pad K.a (r+1)) l • K.d + K.B (oscillation (pad K.v (r+1)) l) := by
  induction l with
  | nil => simp only [oscillation, zero_smul, K.B_zero, add_zero]
  | cons i l ih =>
    simp only [oscillation, sub_smul, K.B_sub]
    rw [K.pad_v r i, ih, add_sub_add_comm]

private theorem shifted_zero (l : List ℕ) (r : ℕ) (h : ∀ i ∈ l, i ≤ r) :
    oscillation (pad K.v r) l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : pad K.v r i = 0 := by
      have := h i (by simp)
      unfold pad
      split
      · rw [show i-r = 0 by omega, K.v_zero]
      · rfl
    rw [oscillation, hi, ih (fun j hj => h j (by simp [hj])), sub_zero]

private theorem coeff_sq (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (r : ℕ) :
    oscillation (pad K.a r) l ^ 2 * K.s ≤ (16/5)^2 * K.s := by
  rcases K.s_nonneg.eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((K.coeff_bound h l hl r).trans (le_abs_self _))) h.le

private theorem block_sq (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (r : ℕ) :
    sq (oscillation (pad K.a r) l • K.d +
      oscillation (pad K.a (r+1)) l • K.B K.d) ≤ 16 * K.s := by
  rw [sq_add, sq_smul, ip_smul_left, ip_smul_right, K.B_ortho, sq_smul]
  have he := mul_le_mul_of_nonneg_left (K.B_sq K.d)
    (_root_.sq_nonneg (oscillation (pad K.a (r+1)) l))
  rw [show sq K.d = K.s from rfl] at he ⊢
  linarith [K.coeff_sq l hl r, K.coeff_sq l hl (r+1), K.s_nonneg]

private theorem shifted_sq (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (n r : ℕ)
    (h : ∀ i ∈ l, i ≤ r + n) : sq (oscillation (pad K.v r) l) ≤ 64 * K.s := by
  induction n generalizing r with
  | zero =>
    rw [K.shifted_zero l r h]
    have h0 : sq (0 : W → ℝ) = 0 := by simp [sq, ip]
    rw [h0]
    linarith [K.s_nonneg]
  | succ n ih =>
    have hu := ih (r+1+1) (by intro i hi; specialize h i hi; omega)
    rw [K.osc_v r l, K.osc_v (r+1) l, K.B_add, K.B_smul, ← add_assoc]
    have hadd (f g : W → ℝ) : sq (f + g) ≤ 2 * sq f + 2 * sq g := by
      rw [sq_add]
      have ht := sq_nonneg (f - g)
      rw [sq_sub] at ht
      linarith
    refine (hadd _ _).trans ?_
    let u := oscillation (pad K.v (r+1+1)) l
    linarith [K.block_sq l hl (r+1), K.B_sq u, K.B_sq (K.B u)]

/-- Uniform control of the alternating sum. Equal indices are allowed. -/
theorem alt_sq (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    sq (K.alt l) ≤ 64 * K.s := by
  have e (t : List ℕ) : K.alt t = oscillation (pad K.v 0) t := by
    induction t with
    | nil => rfl
    | cons i t ih => simp [alt, oscillation, pad, ih]
  rw [e]
  exact K.shifted_sq l hl l.sum 0 fun i hi => by
    rw [zero_add]
    exact List.single_le_sum (fun a _ => Nat.zero_le a) i hi

end Spider.Kernel
