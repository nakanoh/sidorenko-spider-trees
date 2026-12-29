module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Spider

variable {W : Type*}

structure Kernel (W : Type*) where
  S : W → W → ℝ
  skew : ∀ x y, S x y = -S y x
  bound : ∀ x y, |S x y| ≤ 1

variable [Fintype W]
def avg (f : W → ℝ) : ℝ := 𝔼 x, f x
def ip (f g : W → ℝ) : ℝ := 𝔼 x, f x * g x
def sq (f : W → ℝ) : ℝ := ip f f

namespace Kernel
variable (K : Kernel W)
def op (f : W → ℝ) (x : W) : ℝ := 𝔼 y, K.S x y * f y
def d (x : W) : ℝ := 𝔼 y, K.S x y
def s : ℝ := sq K.d
def rho : ℝ := Real.sqrt (1 - K.s)
def lam : ℝ := Real.sqrt K.rho
def T (f : W → ℝ) (x : W) : ℝ := 𝔼 y, (K.S x y - K.d x + K.d y) * f y
def A (f : W → ℝ) (x : W) : ℝ := 𝔼 y, (1 + K.S x y) * f y
def g : ℕ → W → ℝ
  | 0 => fun _ => 1
  | n+1 => K.A (g n)
def mu (n : ℕ) : ℝ := avg (K.g n)
def h (n : ℕ) (x : W) : ℝ := K.g n x - K.mu n
def leg (j : ℕ) (b : Bool) (x : W) : ℝ :=
  𝔼 y, (1 + (if b then K.S x y else K.S y x)) * K.g j y
def legs : List (ℕ × Bool) → W → ℝ
  | [] => fun _ => 1
  | (j,b) :: l => fun x => K.leg j b x * legs l x
end Kernel

def edges (l : List (ℕ × Bool)) : ℕ := (l.map fun p => p.1 + 1).sum

end Spider
