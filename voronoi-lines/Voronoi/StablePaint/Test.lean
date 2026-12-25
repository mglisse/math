import Voronoi.StablePaint.Layer

/-!
# Combining stable palettes with local gap comparisons
-/

namespace Voronoi.StablePaint

open Finset AffinePieces Compression Fast
open scoped Classical
noncomputable section

open OffsetWalks WalkCharts WalkFees WalkLabels Slopes

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [Fintype ι] [LinearOrder ι] {D : ι → α × α → α × α → ℕ}
variable {L : α × α → Slopes.Form} {z₀ : ι → α × α → ℝ}


theorem Scheme.accept (s : Scheme V E P D L z₀ k M) (l : layers ≤ Fintype.card ι)
    (Z : Bool → ℕ → α × α → α × α) (m : e ∈ E) :
    ∃ i A, Accept E k M Z (D i) A e := by
  refine (s.plain Z e).choose (s.ordered e m) ?_ e ⟨e,OffsetWalks.same m⟩ l
  exact fun i x u _ _ _ => s.bounded i x (mem_near.mp u).last _

theorem Scheme.bound (s : Scheme V E P D L z₀ (11*r+1) M)
    (l : layers ≤ Fintype.card ι) (w : Refines V) (u : Log.Tournament fun _ : Unit => P)
    (h₀ : 2*E.card ≤ Towers.tower r) :
    ThinAt V E (WalkFees.price (Fintype.card ι) r) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < layers) l)
  exact classified w u h₀ (L:=fun _ => L) s.exact s.clear
    fun _ Z p _ m => s.accept l Z (Chase.inside p m)

end
end Voronoi.StablePaint
