import Voronoi.SmallStars.Spokes

/-!
# Two continuations of a single edge
-/

namespace Voronoi.SmallStars

open Finset GraphCopies LocalLists Endpoint Compression
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}

def One (V : Bool → Z → β) (E : Finset Z) (P : Z → Z → Prop) :=
  ∀ e ∈ E, More V E false P e → More V E true P e → False

theorem one (test : ∀ F ⊆ E, Small V F → One V F P) :
    One V E P := by
  rintro e m ⟨x,h,l,p⟩ ⟨y,g,r,q⟩
  let B : Finset Z := {e,x,y}
  have s : B ⊆ E := by
    intro w t
    simp only [B,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl <;> assumption
  have he : e ∈ B := by simp [B]
  have hx : x ∈ B := by simp [B]
  have hy : y ∈ B := by simp [B]
  have small : B.card ≤ 6 := by
    exact (card_insert_le ..).trans ((Nat.succ_le_succ (card_insert_le ..)).trans
      (by simp))
  have reach (w) (i : w ∈ B) : Walk V B e 1 w := by
    simp only [B,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl
    · exact (Walk.start he).long (by decide)
    · exact .next (.start he) l hx
    · exact .next (.start he) r hy
  exact test B s ⟨⟨_,he⟩,small,
    fun _ i _ j => ((reach _ i).flip.join (reach _ j)).long (by decide)⟩ e he
    ⟨_,hx,l,p⟩ ⟨_,hy,r,q⟩

end
end Voronoi.SmallStars
