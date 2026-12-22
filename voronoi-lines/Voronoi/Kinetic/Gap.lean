import Voronoi.Kinetic.Samples
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Normalized planar circle tests and separation between neighboring rows
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

/-- The red point is a small affine perturbation of (1,t). -/
def Xr (P : Polynomial ℝ) (ε t : ℝ) := 1+ε*dx P t
def Yr (P : Polynomial ℝ) (ε t : ℝ) := t+ε*dy P t

def raw (P : Polynomial ℝ) (j ε t : ℝ) :=
  (Xr P ε t)^2 + (Yr P ε t-ε*j)*(Yr P ε t-ε*(j+1))

def initial (j ε t : ℝ) := 1+t^2-ε*(2*j+1)*t+ε^2*j*(j+1)

def residual (P : Polynomial ℝ) (j ε t : ℝ) :=
  (1-t^2)*dx P t + 2*t*dy P t +
    ε*((dx P t)^2+(dy P t)^2-(2*j+1)*angle P t-ε*j*(j+1)*dx P t)

def level (P : Polynomial ℝ) (j ε t : ℝ) := residual P j ε t / Xr P ε t

theorem level_eq (j : ℝ) (p : 0 < Xr P ε t) :
    raw P j ε t / Xr P ε t = initial j ε t + ε*level P j ε t := by
  unfold level
  field_simp
  unfold raw Xr Yr initial residual angle
  ring

def cross (P Q : Polynomial ℝ) (j ε t : ℝ) :=
  residual P j ε t * Xr Q ε t - residual Q j ε t * Xr P ε t

theorem level_sub (P Q : Polynomial ℝ) (j ε t : ℝ)
    (p : 0 < Xr P ε t) (q : 0 < Xr Q ε t) :
    level P j ε t - level Q j ε t = cross P Q j ε t / (Xr P ε t * Xr Q ε t) := by
  rw [level,level,cross,div_sub_div _ _ p.ne' q.ne',mul_comm (Xr P ε t)]

theorem cross_self (P Q : Polynomial ℝ) (j ε t : ℝ) :
    cross Q P j ε t = -cross P Q j ε t := by unfold cross; ring

theorem cross_zero (p : P.natDegree ≤ 3) (q : Q.natDegree ≤ 3) (j t : ℝ) :
    cross P Q j 0 t = P.eval t - Q.eval t := by
  simp only [cross,residual,Xr,zero_mul,add_zero,mul_one,response p,response q]

theorem level_zero (p : P.natDegree ≤ 3) (j t : ℝ) :
    level P j 0 t = P.eval t := by
  simp only [level,residual,Xr,zero_mul,add_zero,div_one,response p]

def rot (P : Polynomial ℝ) (j k ε t : ℝ) :=
  -2*angle P t - ε*(j+k+1)*dx P t

def apart (P Q : Polynomial ℝ) (j k ε t : ℝ) :=
  rot P j k ε t * Xr Q ε t - rot Q j k ε t * Xr P ε t

theorem separate (P Q : Polynomial ℝ) (j k ε t : ℝ) :
    cross P Q j ε t - cross P Q k ε t = ε*(j-k)*apart P Q j k ε t := by
  unfold cross residual apart rot
  ring

theorem apart_zero (j k t : ℝ) :
    apart P Q j k 0 t = -2*(angle P t-angle Q t) := by
  unfold apart rot Xr
  ring

theorem smooth (P Q : Polynomial ℝ) (j : ℝ) :
    ContDiff ℝ 1 (fun w : ℝ × ℝ => cross P Q j w.1 w.2) := by
  unfold cross residual Xr angle dx dy
  fun_prop

def speed (P Q : Polynomial ℝ) (j ε t : ℝ) :=
  fderiv ℝ (fun w : ℝ × ℝ => cross P Q j w.1 w.2) (ε,t) (0,1)

theorem speed_ct (P Q : Polynomial ℝ) (j : ℝ) :
    Continuous (fun w : ℝ × ℝ => speed P Q j w.1 w.2) :=
  ((smooth P Q j).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem derivative_cross (P Q : Polynomial ℝ) (j ε t : ℝ) :
    HasDerivAt (cross P Q j ε) (speed P Q j ε t) t :=
  (((smooth P Q j).differentiable one_ne_zero) (ε,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t ε).prodMk (hasDerivAt_id' t))

theorem speed_zero (p : P.natDegree ≤ 3) (q : Q.natDegree ≤ 3) (j t : ℝ) :
    speed P Q j 0 t = (derivative P).eval t - (derivative Q).eval t := by
  have E := derivative_cross P Q j 0 t
  rw [show cross P Q j 0 = (fun t => P.eval t-Q.eval t) from funext (cross_zero p q j)] at E
  exact E.unique ((P.hasDerivAt t).sub (Q.hasDerivAt t))

end
end Voronoi.Kinetic
