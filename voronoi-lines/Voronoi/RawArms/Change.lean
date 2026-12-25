import Voronoi.RawArms.Restrict

/-!
# Transporting a walk to the original vertices and the rank lengths
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder
open scoped Classical
noncomputable section

variable {α β γ : Type} {n m k h : ℕ} {S T E F : Finset α}
variable {V : Bool → α → β} {U : Bool → α → γ}
variable {P Q : α → α → Prop} {a τ : Bool} {e f g z : α} {v w : α → β} {o : Sketch β h}

def Includes (U : Bool → α → γ) (V : Bool → α → β) (E : Finset α)
    (P Q : α → α → Prop) :=
  ∀ ⦃e f a⦄, e ∈ E → f ∈ E → U a e = U a f → P e f → V a e = V a f ∧ Q e f

theorem arm (d : Includes U V E P Q) (l : Arm U E P e a n f) : Arm V E Q e a n f := by
  induction l with
  | start m => exact .start m
  | step m r b l ih =>
    obtain ⟨x,y⟩ := d m l.root r b
    exact .step m x y ih

theorem change (d : Includes U V E P Q) (l : Face U E P n a e f) :
    Face V E Q n a e f := by
  obtain ⟨_,_,u,v,rfl⟩ := l
  exact .of_arms (arm d u) (arm d v)

end
end Voronoi.RawArms
