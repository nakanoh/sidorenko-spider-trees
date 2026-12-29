module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spiders with prescribed first edges

The natural number in each pair is the number of edges **after** the first.
A true bit means the first edge is directed out of the centre.
Every extension uses a fresh vertex and retains all old edges.
-/

@[expose] public section

namespace Spider

open SimpleGraph

/-- A finite directed graph with a permanent centre and a moving tip. -/
structure Frame where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  centre : V
  tip : V
  D : Digraph V

attribute [instance] Frame.fin Frame.dec

namespace Frame

/-- The initial centre, with no incident arcs. -/
def point : Frame where
  V := Unit
  centre := ()
  tip := ()
  D := ⊥

/-- Start the next leg at the common centre. -/
def reset (R : Frame) : Frame := { R with tip := R.centre }

/-- Adjoin a single new leaf at the tip. -/
def add (R : Frame) (b : Bool) : Frame where
  V := Option R.V
  centre := some R.centre
  tip := none
  D := ⟨fun
    | some x, some y => R.D.Adj x y
    | some x, none => x = R.tip ∧ b = true
    | none, some y => y = R.tip ∧ b = false
    | none, none => False⟩

/-- Append the remaining outward arcs of the current leg. -/
def extend (R : Frame) : ℕ → Frame
  | 0 => R
  | j+1 => (R.extend j).add true

/-- Forget the directions, retaining each adjacent pair. -/
def tree (R : Frame) : SimpleGraph R.V := R.D.toSimpleGraphInclusive

end Frame

/-- Start every leg at the original centre, irrespective of the previous tip. -/
def shape : List (ℕ × Bool) → Frame
  | [] => .point
  | (j, b) :: l => ((shape l).reset.add b).extend j

variable {V : Type*}

/-- The graph is the spider with these leg lengths, up to relabeling. -/
def IsSpider (T : SimpleGraph V) (l : List (ℕ × Bool)) : Prop :=
  Nonempty (T ≃g (shape l).tree)

/-- The orientation on the labeled graph agrees with every prescribed edge. -/
def Directed (T : SimpleGraph V) (l : List (ℕ × Bool)) (D : Digraph V) : Prop :=
  ∃ e : T ≃g (shape l).tree, ∀ x y, D.Adj x y ↔ (shape l).D.Adj (e x) (e y)

end Spider
