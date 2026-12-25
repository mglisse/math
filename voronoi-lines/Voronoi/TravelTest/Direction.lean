import Voronoi.TravelTest.Rows

/-!
# Prescribing signs from an earlier mark
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

def Signs (S : Sample R3 χ) (T : ℝ) (σ : Finset S.label → S.label → Bool) :=
  ∀ ⦃i j⦄, Pace S T i j → ∀ x ∈ i, x ∈ j → Advance S i j x (σ i x)

theorem signs (p : Travel.Thin S T) : ∃ σ, Signs S T σ := by
  choose! σ move using p.strides
  refine ⟨σ,?_⟩
  intro i j h x a b
  have v := h.compare _ a b
  exact ⟨v.first,v.last,a,b,move _ v.first _ a _ v⟩

theorem roles {c d : Fin (S.k+2)} (diff : c ≠ d)
    (m : ∀ ⦃x y⦄, F x y → S.RolesAt c d (fun _ _ => True) x y) :
    RoleGraph S F c d ∧ SameSide F := by
  refine ⟨⟨diff,fun _ _ h => ⟨(m h).1,(m h).2.1⟩⟩,?_⟩
  intro x e f v w
  let G := fun _ _ : S.label => True
  let j (e : Edges F) : Edges (S.RolesAt c d G) := ⟨e.val,m e.property⟩
  exact sameSide diff G (e:=j e) (f:=j f) v w

end
end Voronoi.TravelTest
