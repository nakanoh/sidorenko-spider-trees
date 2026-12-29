module

public import Spider.Pairing
public import Spider.Variation
public import Spider.Exponential

/-! Integrate the alternating product bound and restore the powers of the
fourth root. Only the odd case requires the variance of an unpaired leg. -/
@[expose] public section
noncomputable section
open Finset Real
namespace Spider.Kernel
variable {W : Type*} [Fintype W] [Nonempty W] (K : Kernel W)

lemma even_prefix (l : List ℕ) (hl : Even l.length) (hs : l.Pairwise (· ≤ ·))
    (t : List ℕ) {b : ℝ} (hb : 0 ≤ b) (hm : avg (K.product K.lam (alternating t)) ≤ 1)
    (hip : ∀ u, sq u ≤ 64 * K.s → ip (K.product K.lam (alternating t)) (K.op u) ≤ b * K.s) :
    avg (K.product K.lam (alternating (l ++ t))) ≤ exp ((32 + b) * K.s) := by
  have ha := K.alt_sq (l.map (· - 1))
    (List.pairwise_map.mpr (hs.imp fun h => Nat.sub_le_sub_right h 1))
  refine (avg_mono (K.paired_pointwise l t hl)).trans ?_
  exact secant_avg _ _ K.s_nonneg hb (K.product_nn K.lam_pos _) hm
    (fun x => (K.op_sq_le _ x).trans ha) (hip _ ha)

lemma even_mean (l : List ℕ) (hl : Even l.length) (hs : l.Pairwise (· ≤ ·)) :
    avg (K.product K.lam (alternating l)) ≤ exp (40 * K.s) := by
  have h := K.even_prefix l hl hs [] (b := 8) (by norm_num)
    (by simp [alternating, product, avg_const]) (by
      intro u hu
      simpa only [alternating, product, ip, one_mul, avg] using K.op_avg_le hu)
  simpa only [List.append_nil, show (32 : ℝ) + 8 = 40 by norm_num] using h

lemma odd_mean (l : List ℕ) (hl : l.length % 2 ≠ 0) (hs : l.Pairwise (· ≤ ·)) :
    avg (K.product K.lam (alternating l)) ≤ exp (54 * K.s) := by
  cases l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l n =>
    simp only [List.length_append, List.length_singleton] at hl
    have he : Even l.length := Nat.even_iff.mpr (by omega)
    have hm := K.scaled_mean K.lam_pos K.lam_le_one K.lam_ge_rho (n-1)
    have h := K.even_prefix l he (List.pairwise_append.mp hs).1 [n] (b := 64 / 3)
      (by norm_num) (by simpa [alternating, product, show (fun _ : W => (1 : ℝ)) = 1 from rfl]
        using hm) (by
          intro u hu
          simpa [alternating, product, show (fun _ : W => (1 : ℝ)) = 1 from rfl]
            using K.ip_scaled_le hu (n-1))
    exact h.trans (Real.exp_le_exp.mpr (by linarith [K.s_nonneg]))

theorem alternating_bound (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hs : l.Pairwise (· ≤ ·))
    (hc : 2 * l.length + (if l.length % 2 = 0 then 160 else 216) ≤ l.sum) :
    avg (K.legs (alternating l)) ≤ 1 := by
  apply K.absorb (c := if l.length % 2 = 0 then 40 else 54)
    K.lam_pos (by decide : 0 < 4) K.lam_pow_four
  · rw [alternating_length, alternating_edges l hp]; omega
  · rw [alternating_length, alternating_edges l hp]
    split
    · rw [ite_eq_left ‹l.length % 2 = 0›] at hc; norm_num; exact_mod_cast (by omega : 160 ≤ l.sum - 2 * l.length)
    · rw [ite_eq_right ‹l.length % 2 ≠ 0›] at hc; norm_num; exact_mod_cast (by omega : 216 ≤ l.sum - 2 * l.length)
  · split
    · exact K.even_mean l (Nat.even_iff.mpr ‹_›) hs
    · exact K.odd_mean l ‹_› hs

end Spider.Kernel
