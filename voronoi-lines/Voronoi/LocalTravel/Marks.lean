import Voronoi.LocalTravel.Scales

/-!
# Remembering one mark per edge in either direction
-/

namespace Voronoi.LocalTravel

open Finset Exponent Exponent.Count Nearest Travel Synchrony OffsetOrder OffsetWalks LocalPlanes
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {F : S.label → S.label → Prop} {U V N X : R3} {b n m k l h J q : ℕ}
variable {i j : Fin n} {a a' : Bool} {E : Finset (S.label × S.label)}
variable {e f g : S.label × S.label} {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ} {w : Fin b → Fin n}

def mark (R : Ribbon.Rows S F n) (w : Fin b → Fin n) (e : S.label × S.label)
    (i : Fin b) :=
  if h : F e.1 e.2 then R (w i) ⟨e,h⟩
  else if g : F e.2 e.1 then R (w i) ⟨e.swap,g⟩ else ∅

theorem mark_eq (y : F e.1 e.2) (i : Fin b) :
    mark R w e i = R (w i) ⟨e,y⟩ := by rw [mark,dif_pos y]

theorem swap (u : RoleGraph S F r r') (y : e ∈ edges F) :
    mark R w e.swap = mark R w e := by
  have z := mem_edges.mp y
  have m : ¬ F e.2 e.1 := by
    intro h
    exact u.diff ((u.color h).1.symm.trans (u.color z).2)
  funext i
  rw [mark_eq z,mark,dif_neg (show ¬ F e.swap.1 e.swap.2 from m),
    dif_pos (show F e.swap.2 e.swap.1 from z)]
  exact congrArg (R (w i)) (Subtype.ext (Prod.swap_swap e))

theorem hit (p : SetUp S σ F R D) (y : e ∈ edges F) (i : Fin b) :
    S.Hit (mark R w e i) e.1 e.2 := by
  rw [mark_eq (mem_edges.mp y)]
  exact p.hit _ _

theorem point (y : F e.1 e.2) (i : Fin b) (a : Bool) :
    S.Q (mark R w e i) (ends a e) = spot S R (w i) ⟨e,y⟩ a := by
  rw [mark_eq y]
  cases a <;> rfl

end
end Voronoi.LocalTravel
