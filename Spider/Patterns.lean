module

public import Mathlib.Data.List.Basic

@[expose] public section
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
