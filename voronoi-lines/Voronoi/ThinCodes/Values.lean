import Voronoi.SmallStars.Simple
import Voronoi.ContactOrder.Ratio

/-!
# Counting the classes paid by each vertex
-/

namespace Voronoi.ThinCodes

open Finset Exponent Exponent.Count Compression SmallStars
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}
variable {X γ : Type} {K η R₀ δ θ : ℝ} {D : Z → ℝ} {k : ℕ}

def values (E : Finset Z) (f : Z → γ) (v : Z → β) (x : β) :=
  (E.filter fun e => v e = x).image f

theorem occurs {v : Z → β} {f : Z → γ} {i : γ} {x : β} (h : i ∈ values E f v x) :
    ∃ e ∈ E, v e = x ∧ f e = i := by
  obtain ⟨e,g,rfl⟩ := mem_image.mp h
  exact ⟨e,(mem_filter.mp g).1,(mem_filter.mp g).2,rfl⟩

theorem costs (f : Z → γ) (v : Z → β) (b : ∀ x, (values E f v x).card ≤ n) :
    ∑ y ∈ E.image f, ((E.filter fun z => f z = y).image v).card ≤ n*(E.image v).card := by
  let p (x : β) (y : γ) := if y ∈ values E f v x then (1:ℕ) else 0
  have by_vertex (x) : ∑ y ∈ E.image f, p x y ≤ n := by
    unfold p
    rw [← sum_filter,sum_const_nat (fun _ _ => rfl),mul_one]
    exact (card_le_card fun _ h => (mem_filter.mp h).2).trans (b x)
  have by_class (y) :
      ((E.filter fun z => f z = y).image v).card ≤ ∑ x ∈ E.image v, p x y := by
    unfold p
    rw [← sum_filter,sum_const_nat (fun _ _ => rfl),mul_one]
    refine card_le_card ?_
    intro x h
    obtain ⟨e,g,rfl⟩ := mem_image.mp h
    obtain ⟨m,rfl⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ (mem_filter.mpr ⟨m,rfl⟩)⟩
  apply (sum_le_sum (s:=E.image f) (fun y _ => by_class y)).trans
  rw [sum_comm,mul_comm]
  exact sum_le_card_nsmul _ _ _ (fun x _ => by_vertex x)

end
end Voronoi.ThinCodes
