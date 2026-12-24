import Voronoi.Cohesion.Mask
import Voronoi.Cohesion.Refine

/-!
# Freezing the orders while retaining one quarter of the layers
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

/-- Only the relative order of incident edges is frozen.
There is no requirement on the order of two unrelated edges. -/
theorem initial (q : Safe V E W D m k h M) (u : W.card ≤ b)
    (l : 4*r < W.card) (z : loss b d * vertices V E < E.card) :
    ∃ (F : Finset α) (U : Bool → α → Finset α) (J : Finset ι) (P : α → α → Prop),
      Refines V E U F ∧ J ⊆ W ∧ r < J.card ∧ Agrees U F J D P ∧
        Safe U F J D m k h M ∧ d * vertices U F < F.card := by
  let c : α → ℕ := fun _ => 0
  obtain ⟨F,A,L,p,sz⟩ := common V (fun a i _ => strict c D E a i) u z
  obtain ⟨I,w,g,j,t,y⟩ := matched L l
  exact ⟨F,A,I,earlier (D j),copies p,w,g,frozen p w t y,(copies p).keep w q,sz⟩

end
end Voronoi.Cohesion
