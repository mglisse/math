import Voronoi.Cubics.Coordinates
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# A single parabolic trace realizes all cubic comparisons to first order
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

variable {P : Polynomial ℝ}

def height (ε z u : ℝ) := 1/2 + z^2/4 + ε*u/2

/-- Coordinates on the bisector of the adjacent vertical lines. -/
def point (ε r z u : ℝ) : R3 := pt (ε^2*r) (height ε z u) z

def response (a b c d z : ℝ) :=
  (1-z^2/2)*(a+b*z/2) - z*(c+d*z/2)

def gap (a b c d r ε z u : ℝ) :=
  let A := a+b*z/2
  let C := c+d*z/2
  let h := -ε*r + b*(1+ε*A-height ε z u) + C-d*z/2 + ε*d*C
  response a b c d z - u + ε * (A^2-A*u+C^2-z*r + ε^2*(r^2-1/4) -
    h^2/(1+(ε*b)^2+(1+ε*d)^2))

theorem gap_cont {X : Type*} [TopologicalSpace X] {e f g : X → ℝ}
    (he : Continuous e) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => gap a b c d r (e x) (f x) (g x)) := by
  unfold gap response height
  fun_prop (disch := intros; positivity)

theorem gap_identity :
    2*((axis (ε^2*(r-1/2))).score (point ε r z u) -
      (tilt a b c d ε).score (point ε r z u)) =
    ε * gap a b c d r ε z u := by
  have e : (z/2-ε^2*r) + ε*b*(1+ε*(a+b*(z/2))-height ε z u) +
        (1+ε*d)*(z/2+ε*(c+d*(z/2))-z) =
      ε*(-ε*r + b*(1+ε*(a+b*z/2)-height ε z u) + (c+d*z/2)-d*z/2 +
        ε*d*(c+d*z/2)) := by ring
  have sub : ∀ (i j : Site R3) (x : R3),
      2*(i.score x - j.score x) = ‖j.residual x‖^2 - ‖i.residual x‖^2 := by
    intro i j x
    rw [Site.distance,Site.distance]
    ring
  rw [sub,axis_sq,point,pt_x,pt_y,tilt_sq (z/2),e,mul_pow]
  unfold gap response
  dsimp only
  generalize (-ε*r + b*(1+ε*(a+b*z/2)-height ε z u) + (c+d*z/2)-d*z/2 +
    ε*d*(c+d*z/2)) = w
  unfold height
  ring

def A (P : Polynomial ℝ) := P.coeff 0
def B (P : Polynomial ℝ) := -4*P.coeff 3
def C (P : Polynomial ℝ) := -2*P.coeff 3-P.coeff 1
def D (P : Polynomial ℝ) := -P.coeff 0-2*P.coeff 2

def tilted (P : Polynomial ℝ) (ε : ℝ) := tilt (A P) (B P) (C P) (D P) ε
def test (P : Polynomial ℝ) (r ε z u : ℝ) := gap (A P) (B P) (C P) (D P) r ε z u

theorem test_cont {X : Type*} [TopologicalSpace X] {e f g : X → ℝ}
    (he : Continuous e) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => test P r (e x) (f x) (g x)) :=
  gap_cont he hf hg

theorem test_zero (h : P.natDegree ≤ 3) : test P r 0 z u = P.eval z - u := by
  rw [Polynomial.eval_eq_sum_range' (n:=4) (by omega : P.natDegree < 4)]
  simp [test,gap,response,A,B,C,D,Finset.sum_range_succ]
  ring

theorem test_identity :
    2*((axis (ε^2*t)).score (point ε (t+1/2) z u) -
      (tilted P ε).score (point ε (t+1/2) z u)) =
      ε * test P (t+1/2) ε z u := by
  simpa only [add_sub_cancel_right] using
    (gap_identity (a:=A P) (b:=B P) (c:=C P) (d:=D P)
      (r:=t+1/2) (ε:=ε) (z:=z) (u:=u))

end
end Voronoi.Cubics
