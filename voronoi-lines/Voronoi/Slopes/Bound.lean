import Voronoi.Slopes.Ranks

/-!
# One short walk test suffices for all four classes
-/

namespace Voronoi.Slopes

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a b : Bool} {e f g : α} {k r n M : ℕ}

variable {L : Bool → α → View}

open Towers

theorem classes {γ : Type} [Fintype γ] (u : α → γ)
    (test : ∀ S ⊆ E, (∀ e ∈ S, ∀ f ∈ S, u e = u f) → ThinAt V S M) :
    ThinAt V E (Fintype.card γ * M) := by
  rw [← card_univ]
  refine Thin.cover (L:=univ) (fun i => E.filter (fun e => u e = i))
    (fun _ _ => filter_subset ..) (fun e h => ⟨_,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩) ?_
  intro i _
  exact test _ (filter_subset ..) fun _ x _ y =>
    (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm

theorem density (d : Readings V E P L b (11*r+1)) (h : 2*E.card ≤ tower r)
    (u : Tournament fun _ : Unit => P) :
    ThinAt V E (4 * 2^((r+1)*916)) := by
  rw [show (4:ℕ) = Fintype.card (Bool → Bool) by simp]
  apply classes (bits L)
  intro S s same
  obtain ⟨_,p⟩ := d.color s same u
  exact Wages.single h p

end
end Voronoi.Slopes
