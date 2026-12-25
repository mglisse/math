import Voronoi.SlicePlans.Passages

/-!
# One plan per observing edge with the same chosen marks
-/

namespace Voronoi.SlicePlans

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}

abbrev Readings (S : Sample R3 (some d)) (b : ℕ) := S.label → Fin b → Finset S.label

/-- Auxiliary assignment of marks by starting line. Only two
distinct starting lines will ever have to be prescribed. -/
def plan (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f) (z : α × α)
    (C : Readings S b) : Plan S.L b (Fintype.card S.label) where
  f := f
  H j := B j z
  inc := u.inc z
  X i _ t := S.X (C i t)
  cap := (Nat.lt_two_pow_self (n:=Fintype.card S.label)).le
  apart j := v j z

/-- Rank belongs to a physical line. The chord belongs to a pair of vertices. -/
def scenes (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f)
    (z : α × α) (t : Fin b) : WeakOrder.Sketch α (Fintype.card S.label) where
  r x := ((plan u v z (fun _ _ => ∅)).scene t).r (δ x)
  cap x := ((plan u v z (fun _ _ => ∅)).scene t).cap (δ x)
  side x y a := LinearSlice.sign f S.L (δ x) (δ y) (S.X (D (x,y) t)) (δ a)
  same := fun _ _ e x y => congrArg
    (LinearSlice.sign f S.L (δ x) (δ y) (S.X (D (x,y) t)))
    (((plan u v z (fun _ _ => ∅)).scene t).inj e)

theorem rank (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f) (z : α × α)
    (t : Fin b) (x y : α) :
    (scenes u v z t).r x < (scenes u v z t).r y ↔
      Slopes.value (profile f (S.L (δ x))) (B t z) <
      Slopes.value (profile f (S.L (δ y))) (B t z) := by
  rw [read,read]
  exact (plan u v z (fun _ _ => ∅)).lt

theorem same (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f)
    {x y : α} (e : (scenes u v z t).r x = (scenes u v z t).r y) : δ x = δ y :=
  ((plan u v z (fun _ _ => ∅)).scene t).inj e

theorem side (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f) (e z : α × α)
    (i : Fin b) : (scenes u v z i).side = (scenes u v e i).side := rfl

end
end Voronoi.SlicePlans
