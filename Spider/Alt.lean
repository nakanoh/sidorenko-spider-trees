module

public import Spider.Base

/-! Normalization used for alternating the first arcs. -/

@[expose] public section
noncomputable section
namespace Spider.Kernel

variable {W : Type*} [Fintype W] (K : Kernel W)

def a (j : ℕ) : ℝ := K.mu j / K.lam ^ j

def v (j : ℕ) (x : W) : ℝ := K.lam * K.h j x / K.lam ^ j

def alt : List ℕ → W → ℝ
  | [] => 0
  | i :: l => K.v i - alt l

def B (f : W → ℝ) (x : W) : ℝ := K.T f x / K.lam

end Spider.Kernel
