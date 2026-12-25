import Voronoi.TiltedLevel.Level
import Voronoi.HeightPaths.Window

/-!
# Projected lines as functions of station
-/

namespace Voronoi.SideRails

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}
variable {F : Site E}

def rail (D : Site E) (f : Frame E) (O : E) (t : ℝ) :=
  locate D f.e (t+inner ℝ O f.e)

theorem rail_continuous (D : Site E) (f : Frame E) (O : E) :
    Continuous (rail D f O) :=
  (locate_continuous D f.e).comp (continuous_id.add continuous_const)

theorem on_line (D : Site E) (f : Frame E) (O : E) (t : ℝ) :
    ∃ s, rail D f O t = D.atStation s := ⟨_,rfl⟩

theorem point_at (dir : inner ℝ D.u f.e ≠ 0) (X : E) :
    rail D f O (along f O (D.foot X)) = D.foot X := by
  rw [rail,along,inner_sub_left,sub_add_cancel,location D dir]

theorem station (dir : inner ℝ D.u f.e ≠ 0) (t : ℝ) :
    along f O (rail D f O t) = t := by
  rw [along,inner_sub_left,rail,at_location D dir,add_sub_cancel_right]

theorem affine (D : Site E) (a b t : ℝ) :
    rail D f O (t*a+(1-t)*b) = mix (rail D f O a) (rail D f O b) t := by
  unfold mix rail locate Site.atStation
  simp only [div_eq_mul_inv]
  module

theorem read_affine (h : a ≠ b) (t : ℝ) :
    rail D f O t = mix (rail D f O a) (rail D f O b) ((t-b)/(a-b)) := by
  set u := (t-b)/(a-b)
  have e : u*a+(1-u)*b = t := by
    have d := sub_ne_zero.mpr h
    unfold u
    field_simp
    ring
  rw [← affine,e]

def Clear (D F : Site E) (f : Frame E) (O : E) (L : ℝ) :=
  ∀ t ∈ Set.Icc (L/4) (2*L),
    chart f O (rail D f O t) = chart f O (rail F f O t) →
    ∀ s, chart f O (rail D f O s) = chart f O (rail F f O s)

theorem two (h : a ≠ b)
    (x : chart f O (rail D f O a) = chart f O (rail F f O a))
    (y : chart f O (rail D f O b) = chart f O (rail F f O b)) (s : ℝ) :
    chart f O (rail D f O s) = chart f O (rail F f O s) := by
  have g : inner ℝ (rail D f O a) f.T = inner ℝ (rail F f O a) f.T := congrArg Complex.re x
  have k : inner ℝ (rail D f O b) f.T = inner ℝ (rail F f O b) f.T := congrArg Complex.re y
  have l : inner ℝ (rail D f O a) f.e = inner ℝ (rail F f O a) f.e := by
    simpa [chart,along,inner_sub_left] using congrArg Complex.im x
  have m : inner ℝ (rail D f O b) f.e = inner ℝ (rail F f O b) f.e := by
    simpa [chart,along,inner_sub_left] using congrArg Complex.im y
  rw [read_affine (D:=D) h,read_affine (D:=F) h s,chart,chart,along,along,
    inner_sub_left,inner_sub_left,dot_mix,dot_mix,dot_mix,dot_mix,g,k,l,m]

end
end Voronoi.SideRails
