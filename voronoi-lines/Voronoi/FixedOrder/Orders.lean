import Voronoi.FixedOrder.Degree

/-!
# Refining the two ends of each edge
-/

namespace Voronoi.FixedOrder

open Finset Fast Homogeneous Cohesion Pivots Screen
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

variable {X : Finset α → Prop} {N : ℕ}

theorem both (V : Bool → α → β) (p : ∀ a, Pick (V a) E N m X) :
    ∃ F ⊆ E, ∃ U : Bool → α → Finset α, (∀ a, Assigned (V a) E F m X (U a)) ∧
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

theorem refines {U : Bool → α → Finset α} (s : F ⊆ E)
    (q : ∀ a, Assigned (V a) E F m X (U a)) : Refines V E U F := by
  refine ⟨s,?_⟩
  intro e f a h l eq
  exact (q a h).2.1.center (q a h).1 (eq.symm ▸ (q a l).1)

theorem star_member (h : y ∈ star V F a x) : y ∈ F ∧ V a x = V a y :=
  mem_filter.mp h

theorem width {U : Bool → α → Finset α} (z : m ≤ 2^t)
    (q : ∀ a, Assigned (V a) E F m X (U a)) : Width U F t := by
  intro a x h
  refine le_trans (b:=(U a x).card) (card_le_card ?_) ((q a h).2.2.1.trans_le z)
  intro y l
  obtain ⟨i,u⟩ := star_member l
  rw [u]
  exact (q a i).1

end
end Voronoi.FixedOrder
