module

public import Spider.Model
public import Spider.Tournament
public import Spider.Base

/-!
# Structure of the prescribed spider

Adding a leaf preserves connectedness and introduces at most one new edge.
The tree criterion then gives acyclicity and the exact edge count.
-/

@[expose] public section
open SimpleGraph

namespace Spider

namespace Frame

variable (R : Frame) (b : Bool)

lemma old_adj (x y : R.V) :
    (R.add b).tree.Adj (some x) (some y) ↔ R.tree.Adj x y := by
  change (some x ≠ some y ∧ (R.D.Adj x y ∨ R.D.Adj y x)) ↔
    (x ≠ y ∧ (R.D.Adj x y ∨ R.D.Adj y x))
  simp

lemma tip_adj (x : R.V) :
    (R.add b).tree.Adj (some x) none ↔ x = R.tip := by
  change (some x ≠ none ∧ ((x = R.tip ∧ b = true) ∨ (x = R.tip ∧ b = false))) ↔ _
  cases b <;> simp

def old : SimpleGraph.Hom R.tree (R.add b).tree where
  toFun := some
  map_rel' := (R.old_adj b _ _).mpr

theorem connected_add (h : R.tree.Connected) : (R.add b).tree.Connected := by
  have root : ∀ x : Option R.V, (R.add b).tree.Reachable (some R.tip) x := by
    rintro (_ | x)
    · exact ((R.tip_adj b _).mpr rfl).reachable
    · exact (h.preconnected R.tip x).map (R.old b)
  let : Nonempty (R.add b).V := ⟨none⟩
  exact ⟨fun x y => (root x).symm.trans (root y)⟩

theorem card_add_le :
    Nat.card (R.add b).tree.edgeSet ≤ Nat.card R.tree.edgeSet + 1 := by
  classical
  let edge : (R.add b).tree.edgeSet :=
    ⟨s(some R.tip, none), (R.tip_adj b _).mpr rfl⟩
  let f : Option R.tree.edgeSet → (R.add b).tree.edgeSet :=
    fun i => Option.elim i edge (R.old b).mapEdgeSet
  have hf : Function.Surjective f := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      change (R.add b).tree.Adj x y at hz
      change Option R.V at x y
      cases x with
      | none =>
        cases y with
        | none => exact (hz.ne rfl).elim
        | some y =>
          obtain rfl := (R.tip_adj b y).mp hz.symm
          exact ⟨none, Subtype.ext Sym2.eq_swap⟩
      | some x =>
        cases y with
        | none =>
          obtain rfl := (R.tip_adj b x).mp hz
          exact ⟨none, rfl⟩
        | some y =>
          exact ⟨some ⟨s(x,y), (R.old_adj b x y).mp hz⟩, rfl⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hf

theorem tree_add (h : R.tree.IsTree) : (R.add b).tree.IsTree := by
  have hc := R.connected_add b h.connected
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have he : Nat.card R.tree.edgeSet + 1 = Nat.card R.V :=
    (isTree_iff_connected_and_card.mp h).2
  have hv : Nat.card (R.add b).V = Nat.card R.V + 1 := by
    change Nat.card (Option R.V) = _
    simp [Nat.card_eq_fintype_card]
  rw [hv, ← he]
  exact Nat.add_le_add_right (R.card_add_le b) _

def proper : Prop := ∀ x y, R.D.Adj x y → ¬ R.D.Adj y x

theorem proper_add (h : R.proper) : (R.add b).proper := by
  intro x y
  change Option R.V at x y
  cases x <;> cases y <;> cases b <;> simp [add] <;> exact h _ _

theorem orientation (h : R.proper) : R.D.IsOrientation R.tree := by
  refine ⟨?_, ?_⟩
  · intro x y xy
    exact ⟨by rintro rfl; exact h _ _ xy xy, Or.inl xy⟩
  · intro x y xy
    exact ⟨h x y, fun hn => xy.2.resolve_right hn⟩

theorem extend_spec (t : R.tree.IsTree) (p : R.proper) (j : ℕ) :
    (R.extend j).tree.IsTree ∧ (R.extend j).proper ∧
    Fintype.card (R.extend j).V = Fintype.card R.V + j := by
  induction j with
  | zero => exact ⟨t, p, rfl⟩
  | succ j ih =>
    rw [extend]
    refine ⟨tree_add _ _ ih.1, proper_add _ _ ih.2.1, ?_⟩
    change Fintype.card (Option (R.extend j).V) = _
    rw [Fintype.card_option, ih.2.2, Nat.add_assoc]

end Frame

theorem shape_spec (l : List (ℕ × Bool)) :
    (shape l).tree.IsTree ∧ (shape l).proper ∧
    Fintype.card (shape l).V = edges l + 1 := by
  induction l with
  | nil =>
    have h : Frame.point.tree.IsTree := by
      change (Digraph.toSimpleGraphInclusive (⊥ : Digraph Unit)).IsTree
      exact IsTree.of_subsingleton
    refine ⟨h, fun _ _ ha => False.elim ha, ?_⟩
    change Fintype.card Unit = 0 + 1
    simp
  | cons a l ih =>
    obtain ⟨j,b⟩ := a
    rw [shape]
    obtain ⟨t,p,c⟩ := ((shape l).reset.add b).extend_spec
      ((shape l).reset.tree_add b ih.1) ((shape l).reset.proper_add b ih.2.1) j
    refine ⟨t,p,?_⟩
    rw [c]
    change Fintype.card (Option (shape l).V) + j = _
    rw [Fintype.card_option, ih.2.2]
    simp only [edges, List.map_cons, List.sum_cons]
    omega

theorem shape_isTree (l : List (ℕ × Bool)) : (shape l).tree.IsTree :=
  (shape_spec l).1

theorem shape_orientation (l : List (ℕ × Bool)) :
    (shape l).D.IsOrientation (shape l).tree :=
  Frame.orientation _ (shape_spec l).2.1

variable {V : Type*} {T : SimpleGraph V} {l : List (ℕ × Bool)}

theorem IsSpider.isTree (h : IsSpider T l) : T.IsTree := by
  obtain ⟨e⟩ := h
  exact e.isTree_iff.mpr (shape_isTree l)

theorem IsSpider.card [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (h : IsSpider T l) :
    T.edgeFinset.card = edges l := by
  have he := h.isTree.card_edgeFinset
  obtain ⟨e⟩ := h
  have hv := Fintype.card_congr e.toEquiv
  have hs := (shape_spec l).2.2
  omega

end Spider
