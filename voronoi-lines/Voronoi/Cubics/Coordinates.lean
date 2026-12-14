import Voronoi.Arbitrary.Triple
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Distance to a tilted line in ordinary coordinates
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

def pt (x y z : ℝ) : R3 := !₂[x,y,z]

@[simp] theorem pt_x : pt x y z 0 = x := rfl
@[simp] theorem pt_y : pt x y z 1 = y := rfl
@[simp] theorem pt_z : pt x y z 2 = z := rfl

theorem pt_eta (p : R3) : pt (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

theorem inner_pt (p q : R3) :
    ⟪p,q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]
  ring

def through (q v : R3) (ne : v ≠ 0) : Site R3 where
  p := q - ⟪NormedSpace.normalize v,q⟫ • NormedSpace.normalize v
  u := NormedSpace.normalize v
  unit := NormedSpace.norm_normalize ne
  orth := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      NormedSpace.norm_normalize ne,real_inner_comm q]
    ring

variable {Q V : R3}

theorem point_at (ne : V ≠ 0) (s : ℝ) :
    (through Q V ne).atStation ⟪NormedSpace.normalize V,Q+s • V⟫ = Q + s • V := by
  let W := NormedSpace.normalize V
  have E : ⟪W,V⟫ = ‖V‖ := by
    calc
      _ = ⟪W,‖V‖ • W⟫ := by rw [show ‖V‖ • W = V from NormedSpace.norm_smul_normalize V]
      _ = _ := by
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖W‖ = 1 from
          NormedSpace.norm_normalize ne]
        ring
  change Q - ⟪W,Q⟫ • W + ⟪W,Q+s • V⟫ • W = _
  rw [inner_add_right,real_inner_smul_right,E,add_smul,mul_smul,
    show ‖V‖ • W = V from NormedSpace.norm_smul_normalize V]
  abel

theorem through_sq (ne : V ≠ 0) (p : R3) (s : ℝ) :
    ‖(through Q V ne).residual p‖^2 =
      ‖Q + s • V - p‖^2 - ⟪V,Q + s • V - p⟫^2 / ⟪V,V⟫ := by
  rw [norm_sub_rev (Q + s • V),← point_at ne s,Site.distance_decomposition,
    point_at ne,Site.distance,real_inner_self_eq_norm_sq,Site.station]
  change _ = _ + (⟪NormedSpace.normalize V,Q + s • V⟫ -
    ⟪NormedSpace.normalize V,p⟫)^2 - _
  rw [← inner_sub_right,NormedSpace.normalize,real_inner_smul_left]
  ring

theorem foot_mem (ne : V ≠ 0) (p : R3) :
    ∃ s : ℝ, (through Q V ne).foot p = Q + s • V := by
  let W := NormedSpace.normalize V
  refine ⟨(⟪W,p⟫-⟪W,Q⟫)*‖V‖⁻¹,?_⟩
  change Q - ⟪W,Q⟫ • W + ⟪W,p⟫ • W = _
  rw [mul_smul,sub_smul]
  change _ = Q + (⟪W,p⟫ • W - ⟪W,Q⟫ • W)
  abel

def axis (x : ℝ) : Site R3 where
  p := pt x 0 0
  u := pt 0 0 1
  unit := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq,inner_pt]
    simp
  orth := by simp [inner_pt]

theorem axis_foot (p : R3) :
    (axis t).foot p = pt t 0 (p 2) := by
  ext i
  fin_cases i <;> simp [Site.foot, Site.atStation, Site.station,axis,inner_pt]

theorem axis_sq (p : R3) :
    ‖(axis t).residual p‖^2 = (p 0 - t)^2 + (p 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_pt,Site.residual,axis_foot]
  simp
  ring

def tilt (a b c d ε : ℝ) : Site R3 :=
  through (pt 0 (1+ε*a) (ε*c)) (pt 1 (ε*b) (1+ε*d)) (by
    intro h
    have := congrArg (fun p : R3 => p 0) h
    exact one_ne_zero this)

theorem tilt_foot (p : R3) :
    ∃ s : ℝ, (tilt a b c d ε).foot p =
      pt s (1+ε*(a+b*s)) (s+ε*(c+d*s)) := by
  unfold tilt
  obtain ⟨s,e⟩ := foot_mem (Q:=pt 0 (1+ε*a) (ε*c))
    (V:=pt 1 (ε*b) (1+ε*d)) (by
      intro h; exact one_ne_zero (congrArg (fun p : R3 => p 0) h)) p
  refine ⟨s,e.trans ?_⟩
  ext i
  fin_cases i <;> simp <;> ring

/-- Subtracting the improvement from orthogonal projection lets us
evaluate at the old foot parameter, even after changing the line. -/
theorem tilt_sq (s : ℝ) :
    ‖(tilt a b c d ε).residual (pt x y z)‖^2 =
      (s-x)^2 + (1+ε*(a+b*s)-y)^2 + (s+ε*(c+d*s)-z)^2 -
      ((s-x)+ε*b*(1+ε*(a+b*s)-y)+(1+ε*d)*(s+ε*(c+d*s)-z))^2 /
        (1+(ε*b)^2+(1+ε*d)^2) := by
  unfold tilt
  rw [through_sq _ _ s,← real_inner_self_eq_norm_sq,inner_pt,inner_pt,inner_pt]
  simp
  ring

end
end Voronoi.Cubics
