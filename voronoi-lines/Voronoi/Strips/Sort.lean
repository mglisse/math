import Voronoi.Strips.Middle
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Blocks of consecutive ranks in an ordered list
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def index (cap : n * h ≤ m) (i : Fin n) (k : Fin h) : Fin m :=
  ⟨i.val * h + k.val, by
    calc
      _ < i.val * h + h := Nat.add_lt_add_left k.isLt _
      _ = (i.val+1)*h := (Nat.succ_mul ..).symm
      _ ≤ n*h := Nat.mul_le_mul_right h i.isLt
      _ ≤ m := cap⟩

theorem before (cap : n * h ≤ m) {i j : Fin n} (e : i < j) (k l : Fin h) :
    index cap i k < index cap j l := by
  show i.val*h+k.val < j.val*h+l.val
  calc
    _ < i.val*h+h := Nat.add_lt_add_left k.isLt _
    _ = (i.val+1)*h := (Nat.succ_mul ..).symm
    _ ≤ j.val*h := Nat.mul_le_mul_right h e
    _ ≤ _ := Nat.le_add_right ..

theorem across (cap : n * h ≤ m) (i : Fin n) : StrictMono (index cap i) :=
  fun _ _ e => Nat.add_lt_add_left e _

def rank (g : Fin m → ℕ) (cap : n * h ≤ m) (i : Fin n) (k : Fin h) :=
  Tuple.sort g (index cap i k)

theorem rank_mono (g : Fin m → ℕ) (cap : n * h ≤ m) {i j : Fin n} (e : i < j)
    (k l : Fin h) : g (rank g cap i k) ≤ g (rank g cap j l) :=
  Tuple.monotone_sort g (before cap e k l).le

end
end Voronoi.Strips
