import Voronoi.Pace.First

/-!
# Iterating the new reduction
-/

namespace Voronoi.Pace

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {N B A : ℕ} {U W : Finset ι}
variable {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {Z : Bool → ℕ → α → α} {L R : Bool → α → α}
variable {Q : ι → Finset α → Prop}
variable {Y : ι → Track α} {G : Palette 4}

def length : ℕ → ℕ
  | 0 => 1
  | r+1 => length r + 11

def size : ℕ → ℕ
  | 0 => Fast.size 0
  | r+1 => larger (size r)

def layers (k : ℕ) : ℕ → ℕ
  | 0 => Fast.layers k 0
  | r+1 => need (layers k r)

def cost (b : ℕ) : ℕ → ℕ → ℕ
  | 0, M => Fast.cost b 0 M
  | r+1, M => fee b (cost b r (limit M))

theorem length_eq (r : ℕ) : length r = 11*r+1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [length,ih]; omega

theorem size_le (N : ℕ) : N ≤ larger N :=
  (test_le N 3).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans (test_le _ 9))

theorem need_le (B : ℕ) : B ≤ need B := by
  apply le_trans _ (enough _ 9)
  apply le_trans _ (Nat.le_mul_of_pos_left _ positive)
  exact (enough B 3).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 36*36))

end
end Voronoi.Pace
