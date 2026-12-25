import Voronoi.LongGaps.Corner

/-!
# Packing two intervals into the comparison at the other end
-/

namespace Voronoi.LongGaps

open Finset Fast Compression Chase Sprint Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

theorem adjacent (v : Frame V S T Q p h M C) (o : Outer p T a (i+1))
    (l : i+3 ≤ h) (m : Move V T Q a e f) :
    4 * span p a (i+1) e < span p a (i+1) f := by
  have b := v.rich.preceding (v.stamps _ (v.support.1 m.old)) (show i < h by omega) (o m.old)
  rw [Bool.not_not] at b
  exact pair v.rich v.up v.rules v.stamps v.support m.old m.new m.keep m.bigger b l

theorem bridge (d : Frame V S T Q p h M C) (o : Outer p T a j)
    (l : j+2 ≤ h) (m : e ∈ T) (s : u ∈ T) (t : v ∈ T)
    (top : p a (j+1) e < p (!a) j u)
    (mid : p a j u ≤ p (!a) j v)
    (bot : p a j v ≤ p (!a) (j+1) e)
    (b : 64 * width p j u < span p a j f)
    (c : 64 * width p j v < span p a j f) :
    4 * span p a j e < span p a j f := by
  have x := d.rich.alternate (d.stamps _ (d.support.1 m)) (show j < h by omega) (o m)
  rw [Bool.not_not] at x
  have y := (o s).gap
  have z := (o t).gap
  rw [Bool.not_not] at y z
  have r := x.gap
  have q : width p (j+1) e < width p j u + width p j v := by omega
  have i := d.interval o l m
  omega

end
end Voronoi.LongGaps
