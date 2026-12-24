import Voronoi.Homogeneous.Stars

/-!
# Dividing the incident edges between copies of one endpoint
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}

theorem divide (v : α → β) (p : ∀ i ∈ W, Strict E (C i)) (hw : W.card ≤ b)
    (m : ℕ) :
    ∃ F ⊆ E, ∃ g : α → Finset α, Named v E F C W g ∧
      E.card ≤ F.card + threshold b m * (E.image v).card ∧
      m*(F.image g).card ≤ E.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
  by_cases few : E.card ≤ threshold b m * (E.image v).card
  · exact ⟨∅,empty_subset _,fun _ => ∅,by simp [Named],by simpa using few,by simp⟩
  obtain ⟨T,a,z,k⟩ := one p hw (lt_of_not_ge few)
  have ss := sdiff_ssubset a.sub (card_pos.mp (by omega))
  obtain ⟨F,u,g,r,y,d⟩ := ih _ ss (fun i l => (p i l).sub ss.1)
  have len := card_sdiff_add_card_eq_card a.sub
  refine ⟨F ∪ T,union_subset (u.trans ss.1) a.sub,attach g T,?_,?_,?_⟩
  · intro e s
    unfold attach
    split
    next t => exact ⟨t,a,k⟩
    next t =>
      obtain ⟨b,h,j⟩ := r ((mem_union.mp s).resolve_right t)
      exact ⟨b,h.enlarge ss.1,j⟩
  · have dis : Disjoint F T := disjoint_left.mpr fun _ l q => (mem_sdiff.mp (u l)).2 q
    rw [card_union_of_disjoint dis]
    have w := Nat.mul_le_mul_left (threshold b m) (card_le_card (image_mono (f:=v) ss.1))
    omega
  · apply le_trans (Nat.mul_le_mul_left m (attach_card ..))
    rw [Nat.mul_add,Nat.mul_one]
    omega

end
end Voronoi.Homogeneous
