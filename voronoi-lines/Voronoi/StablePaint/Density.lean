import Voronoi.StablePaint.Test

/-!
# An explicit density bound from 1787 locally ordered layers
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


theorem palettes : Fintype.card (Palette 4) = 2^152 := by
  simp only [Palette,Stamp,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  decide

theorem numbers (n : ℕ) (h : 0 < n) :
    (2^23)^9 * ((1787 * 2^152) * ((2^23)^4 * (65+4*n))) ≤ n * 2^469 := by
  have l : 65+4*n ≤ 128*n := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l))).trans ?_
  rw [Nat.mul_comm n]
  simp only [← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  rw [show (469:ℕ) = 256+213 by rfl,pow_add]
  decide

theorem cost (r : ℕ) : WalkFees.price layers r ≤ 2^((r+1)*916+469) := by
  unfold WalkFees.price WalkFees.charge
  rw [palettes,pow_add]
  exact numbers _ (by positivity)

theorem density (s : Scheme V E P D L z₀ (11*r+1) M)
    (l : Fintype.card ι = layers) (w : Refines V) (u : Log.Tournament fun _ : Unit => P)
    (h₀ : 2*E.card ≤ Towers.tower r) :
    ThinAt V E (2^((r+1)*916+469)) :=
  Log.Cut.Overlap.Thin.mono (s.bound l.ge w u h₀) (by rw [l]; exact cost r)

end
end Voronoi.StablePaint
