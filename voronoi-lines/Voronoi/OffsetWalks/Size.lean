import Voronoi.OffsetWalks.Density

/-!
# Counting only the labels used by the graph
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

open Towers Log.Cut.Overlap

theorem mass_bound {U : Finset β} {side : β → Prop}
    (used : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (bip : ∀ e ∈ E, side e.1 ∧ ¬side e.2) : mass E Prod.fst Prod.snd ≤ U.card := by
  have dj : Disjoint (E.image Prod.fst) (E.image Prod.snd) := by
    refine disjoint_left.mpr ?_
    intro z b d
    obtain ⟨e,m,rfl⟩ := mem_image.mp b
    obtain ⟨f,n,k⟩ := mem_image.mp d
    exact (bip f n).2 (k.symm ▸ (bip e m).1)
  unfold mass
  rw [← card_union_of_disjoint dj]
  apply card_le_card
  intro z p
  rcases mem_union.mp p with l|t
  · obtain ⟨e,m,rfl⟩ := mem_image.mp l
    exact (used e m).1
  obtain ⟨f,n,rfl⟩ := mem_image.mp t
  exact (used f n).2

theorem graph [Fintype β] {side : β → Prop} (bip : ∀ e ∈ E, side e.1 ∧ ¬side e.2)
    (s : Local D E (11*(logStar (Fintype.card β)+2)+1)) :
    E.card ≤ 2^((logStar (Fintype.card β)+3)*916) * Fintype.card β := by
  have t := mass_bound (U:=univ) (fun _ _ => ⟨mem_univ _,mem_univ _⟩) bip
  rw [card_univ] at t
  exact (density (sufficient _) s).trans (Nat.mul_le_mul_left _ t)

end
end Voronoi.OffsetWalks
