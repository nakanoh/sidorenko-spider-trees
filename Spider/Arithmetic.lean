module

public import Spider.Patterns
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith

/-! # Edge thresholds for spiders with distinct lengths -/

public section
namespace Spider

/-- A strictly increasing list above a floor has at least the sum of the
consecutive integers starting just above that floor. -/
theorem increasing_sum_lower_bound (l : List ℕ) (a : ℕ)
    (hp : ∀ n ∈ l, a < n) (hs : l.Pairwise (· < ·)) :
    l.length * (l.length + 1) + 2 * a * l.length ≤ 2 * l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, htail⟩ := List.pairwise_cons.mp hs
    have h := ih x hx htail
    have hax : a + 1 ≤ x := hp x List.mem_cons_self
    rw [List.length_cons, List.sum_cons]
    nlinarith [Nat.mul_le_mul_right l.length hax]

theorem distinct_threshold (l : List ℕ) (hp : ∀ n ∈ l, 0 < n) (hs : l.Pairwise (· < ·))
    (hk : (Even l.length ∧ 20 ≤ l.length) ∨ (Odd l.length ∧ 23 ≤ l.length)) :
    2 * l.length + (if l.length % 2 = 0 then 160 else 216) ≤ l.sum := by
  have h := increasing_sum_lower_bound l 0 hp hs
  rcases hk with ⟨he, hn⟩ | ⟨ho, hn⟩
  · simp [Nat.even_iff.mp he]
    nlinarith [Nat.mul_le_mul_right l.length hn]
  · simp [Nat.odd_iff.mp ho]
    nlinarith [Nat.mul_le_mul_right l.length hn]

end Spider
