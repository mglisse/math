import Voronoi.Departure.Sight

/-!
# Testing the second line at a displaced station
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- Signed travel of the projection on one line. The same reference
point in space can supply the zero of station on several lines. -/
def travel (i : Site E) (Z X : E) := i.station X - i.station Z

def offset (i j : Site E) (Z : E) := j.foot Z - i.foot Z

def apart (i j : Site E) (Z : E) (s : ℝ) :=
  offset i j Z + s • (j.u-i.u)

def extra (i j : Site E) (Z X : E) := travel j Z X - travel i Z X

theorem travel_eq (i : Site E) (Z X : E) : i.foot X - i.foot Z = travel i Z X • i.u := by
  unfold Site.foot Site.atStation travel
  module

theorem travel_norm (i : Site E) (Z X : E) : |travel i Z X| = ‖i.foot X-i.foot Z‖ := by
  rw [travel_eq,norm_smul,Real.norm_eq_abs,i.unit,mul_one]

theorem travel_add (i : Site E) (Z Y X : E) :
    travel i Z X = travel i Z Y + travel i Y X := by unfold travel; ring

theorem travel_le (i : Site E) (Z X : E) : |travel i Z X| ≤ ‖X-Z‖ := by
  rw [travel,Site.station,Site.station,← inner_sub_right]
  simpa only [i.unit,one_mul] using abs_real_inner_le_norm i.u (X-Z)

theorem offset_orth (a : i.foot Z = Z) (j : Site E) : inner ℝ (offset i j Z) j.u = 0 := by
  rw [offset,a,← neg_sub,inner_neg_left,real_inner_comm]
  exact neg_eq_zero.mpr (j.residual_orth _)

theorem offset_le (a : i.foot Z = Z) (b : j.foot Y = Y) :
    ‖offset i j Z‖ ≤ ‖Z-Y‖ := by
  rw [offset,a,norm_sub_rev]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have p := j.closest Z (j.station Y)
  rw [show j.atStation (j.station Y) = Y from b] at p
  exact p

theorem chord (i j : Site E) (Z X : E) :
    j.foot X - i.foot X = apart i j Z (travel i Z X) + extra i j Z X • j.u := by
  rw [apart,offset,extra]
  linear_combination (norm := module) (travel_eq j Z X) - (travel_eq i Z X)

theorem across (i j : Site E) (Z X : E) :
    apart i j Z (travel i Z X) = j.atStation (j.station Z + travel i Z X) - i.foot X := by
  rw [apart,offset]
  unfold Site.foot Site.atStation travel
  module

theorem swap (i j : Site E) (Z : E) (s : ℝ) : apart j i Z s = -apart i j Z s := by
  unfold apart offset
  module

/-- The coefficient r is the component of the residual along the pole. -/
structure Ray (f : Frame E) (i : Site E) (X : E) (t x r : ℝ) : Prop where
  pr : 0 < r
  narrow : |x| ≤ tol*t
  eq : i.residual X = r • f.V t x

namespace Ray
variable (h : Ray f i X t x r)
include h

theorem normal : inner ℝ i.u (f.V t x) = 0 := by
  have t := i.residual_orth X
  rw [h.eq,real_inner_smul_right] at t
  exact (mul_eq_zero.mp t).resolve_left h.pr.ne'

theorem power (j : Site E) (Z : E) :
    let G := apart i j Z (travel i Z X)
    2*r*inner ℝ G (f.V t x) + extra i j Z X ^ 2 =
      ‖G‖^2 + 2*(j.score X-i.score X) := by
  intro G
  have w := j.distance_decomposition X (j.station Z + travel i Z X)
  have eq : X - j.atStation (j.station Z + travel i Z X) = i.residual X - G := by
    dsimp only [G]
    rw [across,Site.residual]
    abel
  rw [eq,norm_sub_sq_real,real_inner_comm G,i.distance,
    h.eq,real_inner_smul_right,show j.station Z + travel i Z X - j.station X =
      -extra i j Z X by unfold extra travel; ring,neg_sq] at w
  linarith only [w]

theorem inequality (Z : E) (win : j.score X ≤ i.score X) :
    let G := apart i j Z (travel i Z X)
    2*r*inner ℝ G (f.V t x) ≤ ‖G‖^2 := by
  dsimp only
  linarith only [h.power j Z,sq_nonneg (extra i j Z X),win]

theorem along (j : Site E) :
    inner ℝ j.u (j.foot X-i.foot X) = r*inner ℝ (j.u-i.u) (f.V t x) := by
  have e : j.foot X - i.foot X = i.residual X - j.residual X := by
    unfold Site.residual; abel
  rw [e,inner_sub_right,j.residual_orth,h.eq,real_inner_smul_right,inner_sub_left,h.normal,
    sub_zero,sub_zero]

end Ray

end
end Voronoi.Departure
