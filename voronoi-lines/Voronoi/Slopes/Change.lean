import Voronoi.LongGaps.Both
import Voronoi.Wages.Statement

/-!
# Comparing affine functions observed at different sets of heights
-/

namespace Voronoi.Slopes

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a b : Bool} {e f g : α} {k r n M : ℕ}

abbrev Form := ℝ × ℝ

def value (p : Form) (z : ℝ) := p.1*z + p.2

theorem difference (p q : Form) (x : ℝ) : value (p - q) x = value p x - value q x := by
  simp only [value,Prod.fst_sub,Prod.snd_sub]
  ring

theorem change (p : Form) (x y : ℝ) :
    |value p x - value p y| = |p.1| * |x - y| := by
  rw [← abs_mul]
  congr 1
  unfold value
  ring

/-- An affine gap with its own central height and a finite set of observations. -/
structure View where
  gap : Form
  center : ℝ
  samples : Finset ℝ

def View.steep (v : View) := ∃ x ∈ v.samples, ∃ y ∈ v.samples,
  2*value v.gap y < value v.gap x

/-- It suffices to test the two gaps on the samples of the larger one. -/
structure Before (u v : View) : Prop where
  own : v.center ∈ v.samples
  shared : u.center ∈ v.samples
  pos : ∀ x ∈ v.samples, 0 < value u.gap x
  small : ∀ x ∈ v.samples, 4*value u.gap x < value v.gap x

def reading (v : View) := if v.steep then |v.gap.1| else value v.gap v.center

end
end Voronoi.Slopes
