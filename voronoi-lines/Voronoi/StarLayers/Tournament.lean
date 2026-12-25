import Voronoi.StarLayers.Mask

/-!
# Extending the incident orders without a global transitivity assumption
-/

namespace Voronoi.StarLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {D : Bool → ι → α → ℕ}
variable {m n h d b k i M r p t : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {A : Bool → α → Finset α} {L : Bool → Finset ι}

def which (V : Bool → α → β) (e f : α) : Bool :=
  if V false e = V false f then false else true

def earlierAt (V : Bool → α → β) (D : Bool → ι → α → ℕ) (j : ι) (e f : α) :=
  earlier (D (which V e f) j) e f

theorem symmetry (V : Bool → α → β) (e f : α) :
    which V e f = which V f e := by simp only [which,eq_comm]

theorem tournament (V : Bool → α → β) (D : Bool → ι → α → ℕ) (j : ι) :
    Log.Tournament (fun _ : Unit => earlierAt V D j) := by
  refine ⟨fun _ _ _ l => unequal l,?_⟩
  intro _ e f ne
  simp only [earlierAt,symmetry V f e]
  exact (wins (fun _ : Unit => D (which V e f) j)).reverse () e f ne

def Simple (V : Bool → α → β) :=
  ∀ ⦃e f⦄, V false e = V false f → V true e = V true f → e = f

theorem first (h : Simple V) (x : V a e = V a f) (s : earlierAt V D j e f) :
    earlier (D a j) e f := by
  have ne := unequal s
  unfold earlierAt which at s
  cases a
  · rwa [if_pos x] at s
  rwa [if_neg (fun w => ne (h w x))] at s

end
end Voronoi.StarLayers
