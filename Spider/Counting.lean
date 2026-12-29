module

public import Spider.Graph

/-!
# From directed homomorphisms to products of kernels

The uniform average is over all maps. In the leaf calculation the image of the
new vertex may coincide with any old image. The only relaxation replaces twice
the tournament indicator by a nonnegative kernel with diagonal one.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
open scoped Classical BigOperators

namespace Spider

variable {V W : Type*}

def preserves (D : Digraph V) (G : Digraph W) (f : V → W) : Prop :=
  ∀ x y, D.Adj x y → G.Adj (f x) (f y)

def homInd (D : Digraph V) (G : Digraph W) (f : V → W) : ℝ :=
  if preserves D G f then 1 else 0

theorem homInd_nonneg (D : Digraph V) (G : Digraph W) (f : V → W) :
    0 ≤ homInd D G f := by
  unfold homInd
  split <;> simp

theorem density_as_avg [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) (G : Digraph W) [DecidableRel D.Adj] [DecidableRel G.Adj] :
    D.homDensity G = avg (homInd D G) := by
  let e : Digraph.Hom D G ≃ {f // preserves D G f} :=
    { toFun := fun h => ⟨h.toFun, fun _ _ => h.map_adj'⟩
      invFun := fun h => ⟨h.val, fun {x y} => h.property x y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Digraph.homDensity Digraph.homCount avg homInd
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Nat.cast_pow,
    Fintype.card_congr e, Fintype.card_subtype]

def arc (G : Digraph W) (b : Bool) (x y : W) : Prop :=
  if b then G.Adj x y else G.Adj y x

def arcInd (G : Digraph W) (b : Bool) (x y : W) : ℝ :=
  if arc G b x y then 1 else 0

def tournamentKernel (G : Digraph W) : Kernel W where
  S x y := (if G.Adj x y then 1 else 0) - (if G.Adj y x then 1 else 0)
  skew _ _ := (neg_sub _ _).symm
  bound x y := by split_ifs <;> norm_num

def signed (K : Kernel W) (b : Bool) (x y : W) : ℝ :=
  1 + (if b then K.S x y else K.S y x)

theorem arcInd_le (G : Digraph W) (ht : G.IsTournament) (b : Bool) (x y : W) :
    2 * arcInd G b x y ≤ signed (tournamentKernel G) b x y := by
  have ha : ¬(G.Adj x y ∧ G.Adj y x) := by
    rintro ⟨xy,yx⟩
    exact (ht.2 _ _ (by rintro rfl; exact ht.1 _ xy)).mp xy yx
  cases b <;> by_cases hx : G.Adj x y <;> by_cases hy : G.Adj y x
  all_goals first | exact (ha ⟨hx, hy⟩).elim | norm_num [signed, tournamentKernel, arcInd, arc, hx, hy]

namespace Frame

variable (R : Frame) (G : Digraph W) (b : Bool)

theorem preserves_add (f : Option R.V → W) :
    preserves (R.add b).D G f ↔
      preserves R.D G (f ∘ some) ∧ arc G b (f (some R.tip)) (f none) := by
  constructor
  · intro h
    refine ⟨fun x y => h (some x) (some y), ?_⟩
    cases b
    · exact h none (some R.tip) ⟨rfl, rfl⟩
    · exact h (some R.tip) none ⟨rfl, rfl⟩
  · rintro ⟨h,ha⟩ x y
    change Option R.V at x y
    cases x with
    | none =>
      cases y with
      | none => exact False.elim
      | some y =>
        change (y = R.tip ∧ b = false) → _
        rintro ⟨rfl,rfl⟩
        exact ha
    | some x =>
      cases y with
      | none =>
        change (x = R.tip ∧ b = true) → _
        rintro ⟨rfl,rfl⟩
        exact ha
      | some y => exact h x y

theorem homInd_add (f : Option R.V → W) :
    homInd (R.add b).D G f =
      homInd R.D G (f ∘ some) * arcInd G b (f (some R.tip)) (f none) := by
  unfold homInd arcInd
  rw [preserves_add]
  split_ifs <;> simp_all

variable [Fintype W]

/-- The two weights mark the images of the centre and the current tip. -/
def mass (U H : W → ℝ) : ℝ :=
  𝔼 f : (R.V → W), homInd R.D G f * U (f R.centre) * H (f R.tip)

theorem mass_add (U H : W → ℝ) :
    (R.add b).mass G U H =
      R.mass G U (fun x => 𝔼 y, arcInd G b x y * H y) := by
  let e : (Option R.V → W) ≃ (R.V → W) × W :=
    (Equiv.piOptionEquivProd (β := fun _ : Option R.V => W)).trans (Equiv.prodComm _ _)
  let g : (R.V → W) × W → ℝ := fun p =>
    (homInd R.D G p.1 * U (p.1 R.centre)) * (arcInd G b (p.1 R.tip) p.2 * H p.2)
  calc
    (R.add b).mass G U H = 𝔼 p, g p := by
      unfold mass
      refine Fintype.expect_equiv e _ _ ?_
      intro f
      change homInd (R.add b).D G f * U (f (some R.centre)) * H (f none) =
        homInd R.D G (f ∘ some) * U (f (some R.centre)) *
          (arcInd G b (f (some R.tip)) (f none) * H (f none))
      rw [homInd_add]
      ring
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      unfold mass
      simp only [g, mul_expect]

end Frame

variable [Fintype W]

omit [Fintype W] in
theorem signed_nonneg (K : Kernel W) (b : Bool) (x y : W) :
    0 ≤ signed K b x y := by
  unfold signed
  split <;> linarith [(abs_le.mp (K.bound x y)).1, (abs_le.mp (K.bound y x)).1]

private theorem path_nn (K : Kernel W) (n : ℕ) (x : W) : 0 ≤ K.g n x := by
  induction n generalizing x with
  | zero => simp [Kernel.g]
  | succ n ih =>
    rw [Kernel.g, Kernel.A]
    exact expect_nonneg fun y _ => mul_nonneg (signed_nonneg K true x y) (ih y)

private theorem leg_nn (K : Kernel W) (n : ℕ) (b : Bool) (x : W) : 0 ≤ K.leg n b x :=
  expect_nonneg fun y _ => mul_nonneg (signed_nonneg K b x y) (path_nn K n y)

namespace Frame

variable (R : Frame) (G : Digraph W) (ht : G.IsTournament)
include ht

theorem mass_step (b : Bool) (U H : W → ℝ) (hu : ∀ x, 0 ≤ U x) (hh : ∀ x, 0 ≤ H x) :
    2 * (R.add b).mass G U H ≤
      R.mass G U (fun x => 𝔼 y, signed (tournamentKernel G) b x y * H y) := by
  rw [mass_add, mass, mass, mul_expect]
  refine expect_le_expect ?_
  intro f _
  rw [mul_left_comm (2 : ℝ), mul_expect]
  refine mul_le_mul_of_nonneg_left (expect_le_expect ?_)
    (mul_nonneg (homInd_nonneg _ _ _) (hu _))
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (arcInd_le G ht b _ _) (hh y)

theorem mass_path (j n : ℕ) (U : W → ℝ) (hu : ∀ x, 0 ≤ U x) :
    2 ^ j * (R.extend j).mass G U ((tournamentKernel G).g n) ≤
      R.mass G U ((tournamentKernel G).g (n + j)) := by
  induction j generalizing n with
  | zero => simp [extend]
  | succ j ih =>
    rw [extend, pow_succ, mul_assoc, ← Nat.add_assoc, Nat.add_right_comm n j 1]
    apply le_trans _ (ih (n + 1))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Kernel.g]
    exact (R.extend j).mass_step G ht true _ _ hu (path_nn _ _)

theorem mass_leg (j : ℕ) (b : Bool) (U : W → ℝ) (hu : ∀ x, 0 ≤ U x) :
    2 ^ (j + 1) * ((R.reset.add b).extend j).mass G U (fun _ => 1) ≤
      R.mass G (fun x => U x * (tournamentKernel G).leg j b x) (fun _ => 1) := by
  have h := (R.reset.add b).mass_path G ht j 0 U hu
  rw [Nat.zero_add] at h
  rw [pow_succ', mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  apply le_trans (R.reset.mass_step G ht b U _ hu (path_nn _ j))
  change R.reset.mass G U ((tournamentKernel G).leg j b) ≤ _
  unfold mass
  refine expect_le_expect ?_
  intro f _
  change homInd R.D G f * U (f R.centre) * (tournamentKernel G).leg j b (f R.centre) ≤ _
  simp [mul_assoc]

end Frame

theorem mass_shape (G : Digraph W) (ht : G.IsTournament)
    (l : List (ℕ × Bool)) (U : W → ℝ) (hu : ∀ x, 0 ≤ U x) :
    2 ^ edges l * (shape l).mass G U (fun _ => 1) ≤
      avg (fun x => U x * (tournamentKernel G).legs l x) := by
  induction l generalizing U with
  | nil =>
    change 2 ^ 0 * Frame.point.mass G U _ ≤ _
    rw [pow_zero, one_mul]
    apply le_of_eq
    unfold Frame.mass avg
    refine Fintype.expect_equiv (Equiv.funUnique Unit W) _ _ ?_
    intro f
    have hp : preserves Frame.point.D G f := fun _ _ h => False.elim h
    simp only [homInd, ite_eq_left hp, one_mul, Kernel.legs]
    rfl
  | cons a l ih =>
    obtain ⟨j,b⟩ := a
    have he : edges ((j,b) :: l) = edges l + (j + 1) := by
      simp [edges, add_comm]
    rw [he, pow_add, mul_assoc, shape]
    apply le_trans (mul_le_mul_of_nonneg_left ((shape l).mass_leg G ht j b U hu)
      (by positivity))
    simpa only [Kernel.legs, mul_assoc] using
      ih (fun x => U x * (tournamentKernel G).leg j b x)
        (fun x => mul_nonneg (hu x) (leg_nn _ _ _ _))

theorem density_shape (G : Digraph W) [DecidableRel G.Adj] (ht : G.IsTournament)
    (l : List (ℕ × Bool)) :
    2 ^ edges l * (shape l).D.homDensity G ≤ avg ((tournamentKernel G).legs l) := by
  rw [density_as_avg]
  simpa only [Frame.mass, avg, one_mul, mul_one] using
    mass_shape G ht l (fun _ => 1) (fun _ => zero_le_one)


theorem density_iso {V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (D : Digraph V) (D' : Digraph V') (G : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] [DecidableRel G.Adj]
    (e : V ≃ V') (h : ∀ x y, D.Adj x y ↔ D'.Adj (e x) (e y)) :
    D.homDensity G = D'.homDensity G := by
  rw [density_as_avg, density_as_avg]
  unfold avg
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl W)) _ _ ?_
  intro f
  have hf : preserves D G f ↔ preserves D' G (f ∘ e.symm) := by
    constructor
    · intro hf x y xy
      exact hf _ _ ((h _ _).mpr (by simpa using xy))
    · intro hf x y xy
      simpa using hf _ _ ((h _ _).mp xy)
  change homInd D G f = homInd D' G (f ∘ e.symm)
  simp only [homInd, hf]

universe w

/-- Transport the prescribed directed graph first, then quantify over all hosts. -/
theorem transfer {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (l : List (ℕ × Bool)) (h : IsSpider T l)
    (bound : ∀ {W : Type w} [Fintype W] [Nonempty W] (K : Kernel W), avg (K.legs l) ≤ 1) :
    ∃ (D : Digraph V), Directed T l D ∧ D.IsOrientation T ∧
      ∀ {W : Type w} [Fintype W] [DecidableEq W] [Nonempty W]
        (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  have he := h.card
  obtain ⟨e⟩ := h
  let D : Digraph V := ⟨fun x y => (shape l).D.Adj (e x) (e y)⟩
  refine ⟨D, ⟨e, fun _ _ => Iff.rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y xy
    exact e.map_rel_iff.mp ((shape_orientation l).1 _ _ xy)
  · intro x y xy
    exact (shape_orientation l).2 _ _ (e.map_rel_iff.mpr xy)
  · intro W _ _ _ G _ ht
    rw [density_iso D (shape l).D G e.toEquiv (fun _ _ => Iff.rfl), he, div_pow, one_pow,
      le_div_iff₀ (by positivity), mul_comm]
    exact (density_shape G ht l).trans (bound (tournamentKernel G))

end Spider
