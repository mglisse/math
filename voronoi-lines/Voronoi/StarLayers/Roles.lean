import Voronoi.OrderedLayers.Crossing
import Voronoi.MiddleLayers.Graph

/-!
# The two roles may use different comparison functions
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

open FixedOrder

theorem both {X : Bool → Finset α → Prop} {N : ℕ} (V : Bool → α → β) (p : ∀ a, Pick (V a) E N m (X a)) :
    ∃ F ⊆ E, ∃ U : Bool → α → Finset α, (∀ a, Assigned (V a) E F m (X a) (U a)) ∧
      E.card ≤ F.card + N * vertices V E ∧
      m*vertices U F ≤ 2*E.card := by
  obtain ⟨S,u,f,q,y,j⟩ := divide (V false) (p false)
  obtain ⟨T,v,g,r,z,k⟩ := divide (V true) (p true)
  let Z : Bool → α → Finset α := fun a => if a then g else f
  refine ⟨S ∩ T,(inter_subset_left.trans u),Z,?_,?_,?_⟩
  · intro a e h
    cases a
    · exact q (mem_inter.mp h).1
    exact r (mem_inter.mp h).2
  · unfold vertices
    rw [Nat.mul_add]
    have l := card_inter_add_card_union S T
    have d := card_le_card (union_subset u v)
    omega
  · rw [vertex_formula,Nat.mul_add,two_mul]
    exact Nat.add_le_add
      ((Nat.mul_le_mul_left m (card_le_card (image_mono f inter_subset_left))).trans j)
      ((Nat.mul_le_mul_left m (card_le_card (image_mono g inter_subset_right))).trans k)

end
end Voronoi.StarLayers
