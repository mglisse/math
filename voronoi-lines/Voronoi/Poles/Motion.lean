import Voronoi.Poles.Quadratic
import Voronoi.Cubics.Coordinates

/-!
# Lifting affine planar trajectories to lines
-/

namespace Voronoi.Poles

open Exponent Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β γ ι τ ρ : Type} {m n r : ℕ} {a b c d t u v w z R ε : ℝ}
/-- At time z the point has planar coordinates (a+bz,c+dz). -/
structure Motion where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Motion.x (U : Motion) (z : ℝ) : ℝ := U.a + U.b*z
def Motion.y (U : Motion) (z : ℝ) : ℝ := U.c + U.d*z

def Motion.sq (U : Motion) (z : ℝ) (q : XY) :=
  (U.x z - q.1)^2 + (U.y z - q.2)^2

def Motion.proj (U : Motion) (δ z : ℝ) (q : XY) :=
  U.sq z q - δ^2 * (U.b*(U.x z - q.1) + U.d*(U.y z - q.2))^2 /
    (1+δ^2 * (U.b^2+U.d^2))

def Motion.line (U : Motion) (δ : ℝ) : Site R3 :=
  through (pt (δ*U.a) (δ*U.c) 0) (pt (δ*U.b) (δ*U.d) 1) (by
    intro e
    have := congrArg (fun p : R3 => p 2) e
    exact one_ne_zero this)

def position (δ z : ℝ) (q : XY) := pt (δ*q.1) (δ*q.2) z

theorem Motion.formula (U : Motion) (δ z : ℝ) (q : XY) :
    ‖(U.line δ).residual (position δ z q)‖^2 = δ^2 * U.proj δ z q := by
  rw [line,through_sq _ _ z,← real_inner_self_eq_norm_sq]
  simp only [inner_pt]
  simp [position,proj,sq,x,y]
  ring

theorem Motion.ct {τ : Type} [TopologicalSpace τ] (U : Motion)
    {δ z : τ → ℝ} {q : τ → XY} {t : τ} (hd : ContinuousAt δ t)
    (hz : ContinuousAt z t) (hq : ContinuousAt q t) :
    ContinuousAt (fun v => U.proj (δ v) (z v) (q v)) t := by
  unfold proj sq x y
  fun_prop (disch := positivity)

end
end Voronoi.Poles
