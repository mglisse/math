import Voronoi.FixedOrder.Layer

/-!
# Making copies of a vertex from equal-sized groups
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

def Pick (v : α → β) (E : Finset α) (N m : ℕ) (X : Finset α → Prop) :=
  ∀ F ⊆ E, N * (F.image v).card < F.card → ∃ T, Star v F T ∧ T.card = m ∧ X T

def Assigned (v : α → β) (E F : Finset α) (m : ℕ) (X : Finset α → Prop)
    (g : α → Finset α) :=
  ∀ ⦃e⦄, e ∈ F → e ∈ g e ∧ Star v E (g e) ∧ (g e).card = m ∧ X (g e)

theorem divide (v : α → β) (p : Pick v E N m X) :
    ∃ F ⊆ E, ∃ g : α → Finset α, Assigned v E F m X g ∧
      E.card ≤ F.card + N * (E.image v).card ∧
      m*(F.image g).card ≤ E.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
  by_cases few : E.card ≤ N * (E.image v).card
  · exact ⟨∅,empty_subset _,fun _ => ∅,by simp [Assigned],by simpa using few,by simp⟩
  obtain ⟨T,a,z,k⟩ := p _ Subset.rfl (lt_of_not_ge few)
  have ss := sdiff_ssubset a.sub (card_pos.mp (lt_trans (by decide : 0 < 1) a.size))
  obtain ⟨F,u,g,r,y,d⟩ := ih _ ss (fun R h => p _ (h.trans ss.1))
  have len := card_sdiff_add_card_eq_card a.sub
  refine ⟨F ∪ T,union_subset (u.trans ss.1) a.sub,Homogeneous.attach g T,?_,?_,?_⟩
  · intro e s
    unfold Homogeneous.attach
    split
    next t => exact ⟨t,a,z,k⟩
    next t =>
      obtain ⟨b,h,j⟩ := r ((mem_union.mp s).resolve_right t)
      exact ⟨b,h.enlarge ss.1,j⟩
  · have dis : Disjoint F T := disjoint_left.mpr fun _ l q => (mem_sdiff.mp (u l)).2 q
    rw [card_union_of_disjoint dis]
    have w := Nat.mul_le_mul_left N (card_le_card (image_mono (f:=v) ss.1))
    omega
  · apply le_trans (Nat.mul_le_mul_left m (attach_card ..))
    rw [Nat.mul_add,Nat.mul_one]
    omega

end
end Voronoi.FixedOrder
