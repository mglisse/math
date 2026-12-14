import FreeLines.Geometry
import Mathlib.Tactic.FieldSimp

/-!
# Power scales and polynomial identities

The parameter s tends to zero from above. The polynomials at s = 0 are
continuations of the normalized equations. There is no ball at infinity.
Here r, x and x+L are the longitudinal coordinates of the near centers.
-/

noncomputable section
namespace FreeLines

def leftCenter (s r p : ℝ) := point r (2 - s^2*(p^2+1)) (2*s*p)
def axisCenter (x : ℝ) := point x 0 0
def farCenter (s q : ℝ) := point (1/s^2) 1 q

/-- Send (u,w,t,v) to the intercepts and slopes of the graph. -/
def scale (s : ℝ) (z : Chart) : Chart :=
  (1 + s^2*z.1, s^3*z.2.1, s*z.2.2.1, s^2*z.2.2.2)

def closeTerm (d s w v U T : ℝ) :=
  2*d*U + T^2 + s^2 * (U^2 + (v*(d+s^2*U) - s^2*w*T)^2 - v^2 - s^2*w^2)

def axial (x s : ℝ) (z : Chart) :=
  closeTerm 1 s z.2.1 z.2.2.2 (z.1+s*z.2.1*x) (z.2.2.1+s*z.2.2.2*x)

def leftTerm (r p s : ℝ) (z : Chart) :=
  closeTerm (-1) s z.2.1 z.2.2.2 (z.1+s*z.2.1*r+p^2+1) (z.2.2.1+s*z.2.2.2*r-2*p)

def farTerm (q s : ℝ) (z : Chart) :=
  test (s^3*z.2.1) (s^2*z.2.2.2) (s^2*z.1+s*z.2.1) (s*z.2.2.1+z.2.2.2-q)

def difference (x y s : ℝ) (z : Chart) :=
  2*(z.2.1 + z.2.2.1*z.2.2.2) + 2*s^2*z.1*z.2.1 +
  s*(x+y)*(z.2.2.2^2+s^2*z.2.1^2)

/-- The four normalized equations, in the order of the proof. -/
def normalized (L x r p q s : ℝ) (z : Chart) : Chart :=
  (axial x s z, difference x (x+L) s z, leftTerm r p s z + axial x s z, farTerm q s z)

theorem residual_axis (x s : ℝ) (z : Chart) :
    residual (scale s z) (axisCenter x) = s^2 * axial x s z := by
  change test (s^3*z.2.1) (s^2*z.2.2.2) (1+s^2*z.1+s^3*z.2.1*x-0)
    (s*z.2.2.1+s^2*z.2.2.2*x-0) = _
  unfold test axial closeTerm
  ring

theorem residual_left (s r p : ℝ) (z : Chart) :
    residual (scale s z) (leftCenter s r p) = s^2 * leftTerm r p s z := by
  change test (s^3*z.2.1) (s^2*z.2.2.2) (1+s^2*z.1+s^3*z.2.1*r-(2-s^2*(p^2+1)))
    (s*z.2.2.1+s^2*z.2.2.2*r-2*s*p) = _
  unfold test leftTerm closeTerm
  ring

theorem residual_far {s : ℝ} (hs : s ≠ 0) (q : ℝ) (z : Chart) :
    residual (scale s z) (farCenter s q) = farTerm q s z := by
  change test (s^3*z.2.1) (s^2*z.2.2.2) (1+s^2*z.1+s^3*z.2.1*(1/s^2)-1)
    (s*z.2.2.1+s^2*z.2.2.2*(1/s^2)-q) = _
  unfold farTerm
  congr 1 <;> field_simp
  ring

theorem residual_difference (x y s : ℝ) (z : Chart) :
    residual (scale s z) (axisCenter y) - residual (scale s z) (axisCenter x) =
    (y-x)*s^3 * difference x y s z := by
  rw [residual_axis, residual_axis]
  unfold axial closeTerm difference
  ring

/-- Exact, signed clearance on the whole axial row when the first two
normalized equations vanish. No asymptotic error at the other stations. -/
theorem axial_factor {L x r p q s : ℝ} {z : Chart}
    (h : normalized L x r p q s z = 0) (y : ℝ) :
    residual (scale s z) (axisCenter y) =
      s^4*(z.2.2.2^2 + s^2*z.2.1^2)*(y-x)*(y-(x+L)) := by
  have h₁ : axial x s z = 0 := congrArg Prod.fst h
  have h₂ : difference x (x+L) s z = 0 := congrArg (fun m : Chart => m.2.1) h
  have e : difference x y s z = s*(y-(x+L))*(z.2.2.2^2 + s^2*z.2.1^2) := by
    rw [← sub_zero (difference x y s z), ← h₂]
    unfold difference
    ring
  have a := residual_difference x y s z
  rw [residual_axis x, h₁, mul_zero, sub_zero, e] at a
  rw [a]
  ring

/-- The extension is triangular at scale zero. -/
theorem normalized_zero (L x r p q : ℝ) :
    normalized L x r p q 0 = fun z =>
      (2*z.1+z.2.2.1^2, 2*(z.2.1+z.2.2.1*z.2.2.2), 2*((z.2.2.1-p)^2-1),
        (z.2.2.2-q)^2-1) := by
  funext z
  unfold normalized axial leftTerm closeTerm difference farTerm test
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring

theorem leftTerm_zero (r p : ℝ) (z : Chart) :
    leftTerm r p 0 z = 2*((z.2.2.1-p)^2-1) - (2*z.1+z.2.2.1^2) := by
  unfold leftTerm closeTerm
  ring

theorem farTerm_zero (q : ℝ) (z : Chart) : farTerm q 0 z = (z.2.2.2-q)^2-1 := by
  unfold farTerm test
  ring

end FreeLines
