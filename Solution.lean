module

public import Spider.Conclusion
public import Spider.Counting
public import Spider.Outward
public import Spider.Balanced
public import Spider.Arithmetic

/-! Finite tournament anti-Sidorenko orientations of spiders. -/
public section

namespace SidorenkoConjecture
open Spider
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

/-- All arcs point outwards. The condition concerns the sum of the leg lengths. -/
theorem spider_outward (l : List ℕ) (hp : ∀ n ∈ l, 0 < n) (hk : 4 ≤ l.length)
    (hc : 16 * (2 ^ l.length - l.length - 1) ≤ 3 * (l.sum - 2 * l.length))
    (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  exact ⟨h.isTree, h.card.trans (outward_edges l hp),
    transfer T _ h (fun K => K.outward_bound l hp hk hc)⟩

/-- Every four-leg spider with at least 67 edges has the outward certificate. -/
theorem spider_four (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hk : l.length = 4) (hL : 67 ≤ l.sum) (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  apply spider_outward T l hp (by omega) _ h
  rw [hk]
  norm_num
  omega

/-- Every five-leg spider with at least 149 edges has the outward certificate. -/
theorem spider_five (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hk : l.length = 5) (hL : 149 ≤ l.sum) (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  apply spider_outward T l hp (by omega) _ h
  rw [hk]
  norm_num
  omega

/-- Every six-leg spider with at least 316 edges has the outward certificate. -/
theorem spider_six (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hk : l.length = 6) (hL : 316 ≤ l.sum) (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  apply spider_outward T l hp (by omega) _ h
  rw [hk]
  norm_num
  omega

/-- In particular the legs may all be different. -/
theorem spider_234m (m : ℕ) (hm : 58 ≤ m)
    (h : IsSpider T (outward [2,3,4,m])) :
    Certificate.{u,v} T [2,3,4,m] (outward [2,3,4,m]) := by
  apply spider_four T _ _ rfl _ h
  · simp; omega
  · simp; omega

/-- In sorted order, reverse exactly the centre edge of every second leg. -/
theorem spider_alternating (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (_hk : 4 ≤ l.length) (hs : l.Pairwise (· ≤ ·))
    (hc : 2 * l.length + (if l.length % 2 = 0 then 160 else 216) ≤ l.sum)
    (h : IsSpider T (alternating l)) :
    Certificate.{u,v} T l (alternating l) := by
  -- The analytic estimate also holds below four legs. The comparison uses the cited range.
  exact ⟨h.isTree, h.card.trans (alternating_edges l hp),
    transfer T _ h (fun K => K.alternating_bound l hp hs hc)⟩

/-- Distinct positive lengths in increasing order need no further sum condition. -/
theorem spider_distinct (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hs : l.Pairwise (· < ·))
    (hk : (Even l.length ∧ 20 ≤ l.length) ∨ (Odd l.length ∧ 23 ≤ l.length))
    (h : IsSpider T (alternating l)) :
    Certificate.{u,v} T l (alternating l) := by
  exact spider_alternating T l hp (by omega) (hs.imp fun hlt => hlt.le)
    (distinct_threshold l hp hs hk) h

/-- The upstream finite statement restricted solely by the family predicate Covered. -/
theorem tournament_anti_sidorenko_trees_of_spider :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Covered T →
      T.IsTree →
      ∃ (D : Digraph V),
        D.IsOrientation T ∧
        ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
          (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament →
          Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  rintro V _ _ T _ ⟨l,hp,hk,⟨hc,h⟩ | ⟨hs,hc,h⟩⟩ _
  · obtain ⟨D,_,ho,hb⟩ := (spider_outward T l hp hk hc h).2.2
    exact ⟨D,ho,hb⟩
  · obtain ⟨D,_,ho,hb⟩ := (spider_alternating T l hp hk hs hc h).2.2
    exact ⟨D,ho,hb⟩

end SidorenkoConjecture
