import Voronoi.MiddleLayers.Transfer

/-!
# Density bound with exceptions local to each comparison
-/

namespace Voronoi.MiddleLayers

open Finset Log Compression Fast Chase OffsetWalks WalkCharts Slopes StablePaint AffinePieces AffineWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {t z₀ : ι → α × α → ℝ}
variable {p L : α × α → Form} {D : ι → α × α → α × α → ℕ}
variable {I J B : Finset ι} {b : ℕ} {i j l : ι}

theorem graph [Fintype α] (s : Times E I t (reach (11*r+1)))
    (q : Checks V E P I p t (11*r+1) b) (l : length b ≤ I.card)
    (w : Refines V) (u : Tournament fun _ : Unit => P) (h₀ : Towers.logStar (Fintype.card α)+2 ≤ r) :
    ThinAt V E (2^((r+1)*916+469)) := by
  obtain ⟨_,_,_,x⟩ := interpolate s q l
  exact AffineWalks.graph x (Fintype.card_fin _) w u h₀

end
end Voronoi.MiddleLayers
