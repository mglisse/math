import Voronoi.RawArms.Values

/-!
# Comparing affine lengths along the two arms
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder Slopes
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

open OffsetOrder AffineStars

theorem affine {z₀ : ℝ} (r : ∀ a b, o.r a < o.r b ↔ value (p a) z₀ < value (p b) z₀)
    (d : Order o Prod.fst Prod.snd S T τ)
    (u : Retains V)
    (q : ∀ ⦃x y c⦄, x ∈ S → y ∈ S → V c x = V c y → P x y →
      score o c x < score o c y) (l : Face V S P n a e f) :
    value (gap p e) z₀ < value (gap p f) z₀ := by
  have w : Includes V ends S P (ascend (length o ends)) :=
    fun _ _ _ m n t h =>
      ⟨u t,rise (fun _ x => d.up (d.sub x)) m (u t) (q m n t h)⟩
  rw [gap,gap,difference,difference]
  exact compare (x:=fun e => value (p e) z₀) r d w l

end
end Voronoi.RawArms
