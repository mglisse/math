import Voronoi.CenterSlice.Interpolate

/-!
# Supporting points from the crossing to a common station
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

/-- Start at coordinate a, where the edge crosses the separating plane.
Finish at coordinate b, the same for all stations on this side. -/
structure Trace (A : α → Site E) (B : β → Site E) (i : α) (f : Frame E)
    (X : E) (a b H : ℝ) (p : ℝ → E) : Prop where
  level : inner ℝ X f.N = H
  cont : Continuous p
  coord : ∀ s, inner ℝ (p s) f.e = s
  start : Supports A B i X (p a)
  inside : ∀ s ∈ Set.Icc a b, ∃ Z, inner ℝ Z f.N = H ∧ Supports A B i Z (p s)
  stop : p b = locate (A i) f.e b

theorem trace (w : Win A B i j X) (h : inner ℝ X f.N = H)
    (g : inner ℝ ((B j).foot X) f.e < a) (l : a < inner ℝ ((A i).foot X) f.e)
    (r : Track A B i f X b H) :
    Trace A B i f X a b H (curve f.e (A i) X ((B j).foot X)) := by
  have d := g.trans l
  refine ⟨h,continuous d r.direction,coordinate d r.direction,?_,?_,terminal d r.direction r.stop⟩
  · rw [curve,if_pos l.le]
    exact chord w (weight g l.le).1 (weight g l.le).2
  intro s m
  rw [curve]
  split
  · next le =>
    have t := weight (g.trans_le m.1) le
    exact ⟨X,h,chord w t.1 t.2⟩
  · next nt => exact r.available s ⟨le_of_not_ge nt,m.2⟩

end
end Voronoi.CenterSlice
