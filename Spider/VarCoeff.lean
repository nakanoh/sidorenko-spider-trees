module

public import Spider.Drop

/-!
# Alternating coefficients with repetitions

The sum of positive drops is at most 16/5. Add these running drops to
the original means to obtain a second increasing sequence bounded by 16/5.
Zero padding at the left preserves this representation. Alternating
sums of the two increasing sequences have the same sign.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Spider.Kernel

section Shift
variable {α : Type*} [Zero α]

def pad (f : ℕ → α) (r j : ℕ) : α := if r ≤ j then f (j-r) else 0

def oscillation [Sub α] (f : ℕ → α) : List ℕ → α
  | [] => 0
  | j :: t => f j - oscillation f t

end Shift

private theorem mono_pad {f : ℕ → ℝ} (hf : Monotone f) (hf0 : 0 ≤ f 0) (r : ℕ) :
    Monotone (pad f r) := by
  intro i j hij
  simp only [pad]
  split_ifs with hi hj hj
  · exact hf (by omega)
  · omega
  · exact hf0.trans (hf (Nat.zero_le _))
  · exact le_rfl

private theorem osc_mono {f : ℕ → ℝ} (hf : Monotone f) (l : List ℕ)
    (hl : l.Pairwise (· ≤ ·)) (lo c : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ c)
    (h : ∀ j ∈ l, lo ≤ f j ∧ f j ≤ c) :
    (Even l.length → lo - c ≤ oscillation f l ∧ oscillation f l ≤ 0) ∧
    (¬Even l.length → lo ≤ oscillation f l ∧ oscillation f l ≤ c) := by
  induction l generalizing lo with
  | nil =>
    simp only [List.length_nil, oscillation]
    exact ⟨fun _ => ⟨sub_nonpos.mpr hle, le_rfl⟩, fun hn => (hn ⟨0,rfl⟩).elim⟩
  | cons j l ih =>
    have hj := h j (by simp)
    obtain ⟨hjl, ht⟩ := List.pairwise_cons.mp hl
    have h' := ih ht (f j) (hlo.trans hj.1) hj.2
      (fun i hi => ⟨hf (hjl i hi), (h i (by simp [hi])).2⟩)
    simp only [List.length_cons, Nat.even_add_one, not_not, oscillation]
    constructor
    · intro hn
      have hu := h'.2 hn
      constructor <;> linarith
    · intro he
      have hu := h'.1 he
      constructor <;> linarith

private theorem osc_diff {f g h : ℕ → ℝ} (he : ∀ i, f i - g i = h i)
    (r : ℕ) (l : List ℕ) :
    oscillation (pad f r) l - oscillation (pad g r) l = oscillation (pad h r) l := by
  induction l with
  | nil => simp [oscillation]
  | cons i l ih =>
    have e : pad f r i - pad g r i = pad h r i := by
      simp only [pad]
      split
      · exact he _
      · ring
    simp only [oscillation]
    linarith

variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

/-- Each coefficient of the centered alternating sum satisfies the same
bound, independent of both the shift and the number of legs. -/
theorem coeff_bound (hs : 0 < K.s) (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (r : ℕ) :
    |oscillation (pad K.a r) l| ≤ 16 / 5 := by
  let p := fun n => ∑ i ∈ range n, max (K.a i - K.a (i+1)) 0
  let f := fun n => p n + K.a n
  let g := fun n => p n
  have hp (n : ℕ) : p (n+1) = p n + max (K.a n - K.a (n+1)) 0 := by
    simp only [p, sum_range_succ]
  have hf : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    unfold f
    rw [hp]
    linarith [le_max_left (K.a n - K.a (n+1)) (0:ℝ)]
  have hg : Monotone g := by
    apply monotone_nat_of_le_succ
    intro n
    unfold g
    rw [hp]
    exact le_add_of_nonneg_right (le_max_right _ _)
  have hf0 : 0 ≤ f 0 := by simp [f, p, K.a_zero]
  have hg0 : 0 ≤ g 0 := by simp [g, p]
  have hfu (i : ℕ) : f i ≤ 16/5 := by
    suffices f i ≤ 16/5 + (0 : ℝ) by simpa using this
    apply ge_of_tendsto (tendsto_const_nhds.add (K.a_summable hs).tendsto_atTop_zero)
    filter_upwards [eventually_ge_atTop i] with n hn
    refine (hf hn).trans ?_
    unfold f p
    exact add_le_add_left (K.drop_sum_le n) _
  have hgu (i : ℕ) : g i ≤ 16/5 := K.drop_sum_le i
  have pf := mono_pad hf hf0 r
  have pg := mono_pad hg hg0 r
  have hf' := osc_mono pf l hl 0 (16/5) le_rfl (by norm_num) (by
    intro i _
    unfold pad
    split
    · exact ⟨hf0.trans (hf (Nat.zero_le _)), hfu _⟩
    · norm_num)
  have hg' := osc_mono pg l hl 0 (16/5) le_rfl (by norm_num) (by
    intro i _
    unfold pad
    split
    · exact ⟨hg0.trans (hg (Nat.zero_le _)), hgu _⟩
    · norm_num)
  have e := osc_diff (f := f) (g := g) (h := K.a) (fun i => by unfold f g; ring) r l
  by_cases h : Even l.length
  · exact abs_le.2 ⟨by linarith [hf'.1 h, hg'.1 h], by linarith [hf'.1 h, hg'.1 h]⟩
  · exact abs_le.2 ⟨by linarith [hf'.2 h, hg'.2 h], by linarith [hf'.2 h, hg'.2 h]⟩

end Spider.Kernel
