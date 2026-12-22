import Voronoi.Changes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# The cubic response of one red point to a change in its motion
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

/-- Change position by (dx t,dy t) times a small parameter. -/
def dx (P : Polynomial ℝ) (t : ℝ) := P.coeff 0 - P.coeff 3*t

def dy (P : Polynomial ℝ) (t : ℝ) :=
  (P.coeff 1+P.coeff 3+(P.coeff 2+P.coeff 0)*t)/2

def angle (P : Polynomial ℝ) (t : ℝ) := dy P t - t*dx P t

theorem response (d : P.natDegree ≤ 3) (t : ℝ) :
    (1-t^2)*dx P t + 2*t*dy P t = P.eval t := by
  rw [eval_eq_sum_range' (n:=4) (by omega : P.natDegree < 4)]
  simp [dx,dy,Finset.sum_range_succ]
  ring

/-- Twice dy minus t dx does not use the constant coefficient. -/
def obstruction (P : Polynomial ℝ) : Polynomial ℝ :=
  C (P.coeff 1+P.coeff 3) + C (P.coeff 2)*X + C (P.coeff 3)*X^2

theorem obs_eval (P : Polynomial ℝ) (t : ℝ) :
    (obstruction P).eval t = 2*dy P t - t*dx P t := by
  simp [obstruction,dy,dx]
  ring

theorem obs_zero (d : P.natDegree ≤ 3) (h : obstruction P = 0) :
    P = C (P.coeff 0) := by
  have E (t : ℝ) : 2*dy P t - t*dx P t = 0 := by rw [← obs_eval,h,eval_zero]
  have z := E 0
  have u := E 1
  have v := E (-1)
  simp only [dx,dy] at z u v
  apply Polynomial.ext
  intro n
  rcases n with _|_|_|_|n
  · simp
  · simp; linarith
  · simp; linarith
  · simp; linarith
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_C]
  simp

/-- When the heights agree, equality of angular variations forces
both components of the motion perturbation to agree. -/
theorem obs_angle (p : P.natDegree ≤ 3) (q : Q.natDegree ≤ 3) (e : P.eval t = Q.eval t)
    (a : angle P t = angle Q t) : (obstruction (P-Q)).eval t = 0 := by
  unfold angle at a
  have f : (1+t^2)*(dx P t - dx Q t) = 0 := by
    linear_combination response p t - response q t + e - 2*t*a
  have g := (mul_eq_zero.mp f).resolve_left (by positivity)
  have x : dx (P-Q) t = dx P t - dx Q t := by simp [dx]; ring
  have y : dy (P-Q) t = dy P t - dy Q t := by simp [dy]; ring
  rw [obs_eval,x,y,g]
  linear_combination 2*a + 2*t*g

def Clean (P Q : Polynomial ℝ) : Prop :=
  P ≠ Q ∧ ∀ t, P.eval t = Q.eval t →
    (derivative P).eval t ≠ (derivative Q).eval t ∧ angle P t ≠ angle Q t

theorem Clean.symm (e : Clean P Q) : Clean Q P :=
  ⟨e.1.symm,fun t a => ⟨(e.2 t a.symm).1.symm,(e.2 t a.symm).2.symm⟩⟩

end
end Voronoi.Kinetic
