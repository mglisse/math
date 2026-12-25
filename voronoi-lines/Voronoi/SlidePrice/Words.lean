import Voronoi.LocalArms.Count

/-!
# Grouping edges by a single bit per layer
-/

namespace Voronoi.SlidePrice

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars Compression
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α} {B : ℕ}

theorem word [Fintype ι] (g : α × α → ι → Bool) (u : 2*m < I.card)
    (test : ∀ F ⊆ E, ∀ J ⊆ I, m < J.card → ∀ τ, (∀ e ∈ F, ∀ i ∈ J, g e i = τ) →
      ThinAt V F d) : ThinAt V E (2^Fintype.card ι * d) := by
  rw [← Fintype.card_bool,← Fintype.card_fun]
  apply Slopes.classes g
  intro F s h
  rcases F.eq_empty_or_nonempty with z|⟨e,j⟩
  · exact (show F.card = 0 by rw [z,card_empty]).le.trans (Nat.zero_le _)
  have f : ∀ i ∈ I, g e i ∈ univ := fun _ _ => mem_univ _
  obtain ⟨τ,_,q⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to f
    (n:=m) (by rwa [card_univ,Fintype.card_bool])
  refine test F s _ (filter_subset ..) q τ ?_
  intro x a i b
  exact (congrFun (h x a e j) i).trans (mem_filter.mp b).2

end
end Voronoi.SlidePrice
