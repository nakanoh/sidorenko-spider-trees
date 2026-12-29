module

public import Spider.Model
public import Spider.Patterns
public import Spider.Tournament

@[expose] public section
namespace Spider
open scoped Classical

/-- For the prescribed pattern, certify the tree, its size, and a single
orientation chosen before quantifying over nonempty finite tournaments. -/
def Certificate {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (l : List ℕ) (p : List (ℕ × Bool)) : Prop :=
  T.IsTree ∧ T.edgeFinset.card = l.sum ∧
    ∃ (D : Digraph V), Directed T p D ∧ D.IsOrientation T ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
        (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- The union of the two sufficient numerical regimes with the corresponding
undirected spider shapes. This predicate contains no density assumption. -/
def Covered {V : Type*} (T : SimpleGraph V) : Prop :=
  ∃ l : List ℕ, (∀ n ∈ l, 0 < n) ∧ 4 ≤ l.length ∧
    ((16 * (2 ^ l.length - l.length - 1) ≤ 3 * (l.sum - 2 * l.length) ∧
        IsSpider T (outward l)) ∨
      (l.Pairwise (· ≤ ·) ∧
        2 * l.length + (if l.length % 2 = 0 then 160 else 216) ≤ l.sum ∧
        IsSpider T (alternating l)))

end Spider
