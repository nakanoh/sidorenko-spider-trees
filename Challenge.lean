module
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.Basic

/-!
# Tournament anti-Sidorenko bounds for spiders

Only the finite, directed question at line 154 of the pinned source is at issue.
Neither a theorem for all trees nor a result about the undirected bipartite
problem is asserted. Lengths count edges. All host maps are allowed.
The Digraph declarations are from Formal Conjectures, blob b092b9348375ba18f40a0f0fa5c600e965deb69e.
-/

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
Note that `f` is a general mapping and is not required to be injective.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

/--
The number of homomorphisms from a digraph `D` to a digraph `D'`.
-/
noncomputable def homCount (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℕ :=
  Fintype.card (D →g D')

/--
The **homomorphism density** $t_D(D')$ of a digraph $D$ in a digraph $D'$.
It is defined as `#Hom(D, D') / |W|^{|V|}`.
-/
noncomputable def homDensity (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℝ :=
  (homCount D D' : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end Digraph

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

namespace Spider

/-- Encode each positive length by the length remaining after its first edge.
The first edge of every leg points away from the centre. -/
def outward (l : List ℕ) : List (ℕ × Bool) := l.map fun n => (n - 1, true)

/-- In order of increasing length, reverse only the first edge of each
even-numbered leg, numbering from one. -/
def alternating : List ℕ → List (ℕ × Bool)
  | [] => []
  | [n] => [(n - 1, true)]
  | n :: m :: l => (n - 1, true) :: (m - 1, false) :: alternating l

end Spider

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
  sorry

/-- Every four-leg spider with at least 67 edges has the outward certificate. -/
theorem spider_four (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hk : l.length = 4) (hL : 67 ≤ l.sum) (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  sorry

/-- Every five-leg spider with at least 149 edges has the outward certificate. -/
theorem spider_five (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hk : l.length = 5) (hL : 149 ≤ l.sum) (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  sorry

/-- Every six-leg spider with at least 316 edges has the outward certificate. -/
theorem spider_six (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hk : l.length = 6) (hL : 316 ≤ l.sum) (h : IsSpider T (outward l)) :
    Certificate.{u,v} T l (outward l) := by
  sorry

/-- In particular the legs may all be different. -/
theorem spider_234m (m : ℕ) (hm : 58 ≤ m)
    (h : IsSpider T (outward [2,3,4,m])) :
    Certificate.{u,v} T [2,3,4,m] (outward [2,3,4,m]) := by
  sorry

/-- In sorted order, reverse exactly the centre edge of every second leg. -/
theorem spider_alternating (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (_hk : 4 ≤ l.length) (hs : l.Pairwise (· ≤ ·))
    (hc : 2 * l.length + (if l.length % 2 = 0 then 160 else 216) ≤ l.sum)
    (h : IsSpider T (alternating l)) :
    Certificate.{u,v} T l (alternating l) := by
  sorry

/-- Distinct positive lengths in increasing order need no further sum condition. -/
theorem spider_distinct (l : List ℕ) (hp : ∀ n ∈ l, 0 < n)
    (hs : l.Pairwise (· < ·))
    (hk : (Even l.length ∧ 20 ≤ l.length) ∨ (Odd l.length ∧ 23 ≤ l.length))
    (h : IsSpider T (alternating l)) :
    Certificate.{u,v} T l (alternating l) := by
  sorry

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
  sorry

end SidorenkoConjecture
