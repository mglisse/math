import Voronoi.SpotBands.Shell
import Voronoi.NodeRings.Select
import Voronoi.RadialMoves.Estimate
import Voronoi.Anchors.Passage

/-!
# Grouping selected times into consecutive blocks
-/

namespace Voronoi.SpotMoves

open Finset Exponent Exponent.Count Nearest Exponent.Spatial CoreTable PlaneCopies Compression Anchors Orders.Space NodeRings
open scoped Classical
noncomputable section

variable {b D : ℕ}

def length (D b : ℕ) := b*(12*D+1)

def atIndex (i : Fin b) (t : Fin (12*D+1)) : Fin (length D b) :=
  ⟨i.val*(12*D+1)+t.val,by
    have := Nat.mul_le_mul_right (12*D+1) i.isLt
    rw [Nat.succ_mul] at this
    unfold length
    omega⟩

theorem inject (i : Fin b) : Function.Injective (atIndex (D:=D) i) := by
  intro t r h
  have e := congrArg Fin.val h
  change _ + t.val = _ + r.val at e
  exact Fin.ext (Nat.add_left_cancel e)

def first (D : ℕ) (i : Fin b) := atIndex (D:=D) i 0
def last (D : ℕ) (i : Fin b) := atIndex i (Fin.last (12*D))

theorem inside (i : Fin b) (t : Fin (12*D+1)) :
    first D i ≤ atIndex i t ∧ atIndex i t ≤ last D i :=
  ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.add_le_add_left (Nat.le_of_lt_succ t.isLt) _⟩

theorem gap {i j : Fin b} (D : ℕ) (h : i < j) : last D i < first D j := by
  have t := Nat.mul_le_mul_right (12*D+1) (show i.val+1 ≤ j.val from h)
  rw [Nat.succ_mul] at t
  change i.val*(12*D+1)+12*D < j.val*(12*D+1)+0
  omega

theorem many (D b : ℕ) : 0 < length D (b+1) :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

end
end Voronoi.SpotMoves
