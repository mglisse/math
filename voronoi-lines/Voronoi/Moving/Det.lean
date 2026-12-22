import Voronoi.Kinetic.Definition
import Voronoi.Arbitrary.Inversion
import Voronoi.Poles.Motion

/-!
# Three different points on a circle are noncollinear
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

def det (x y u v : ℝ) : ℝ := x*v-y*u

def area (A B C : Plane) :=
  det (B 0-A 0) (B 1-A 1) (C 0-A 0) (C 1-A 1)

theorem coords (A B : Plane) :
    dist A B ^ 2 = (A 0 - B 0)^2 + (A 1 - B 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_succ,Real.dist_eq,sq_abs]

theorem same_radius (h : dist B o ^ 2 = dist A o ^ 2) :
    dist A B ^ 2 = 2*((o 0-A 0)*(B 0-A 0)+(o 1-A 1)*(B 1-A 1)) := by
  rw [coords,coords] at h
  rw [coords]
  linear_combination h

theorem collinear (e : area A B C = 0)
    (b : dist B o ^ 2 = dist A o ^ 2) (c : dist C o ^ 2 = dist A o ^ 2) :
    ∀ i, dist A B ^ 2 * (C i - A i) = dist A C ^ 2 * (B i - A i) := by
  rw [same_radius b,same_radius c]
  unfold area det at e
  intro i
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
  · linear_combination -2*(o 1 - A 1)*e
  · linear_combination 2*(o 0 - A 0)*e

theorem nonzero (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (b : dist B o ^ 2 = dist A o ^ 2) (c : dist C o ^ 2 = dist A o ^ 2) :
    area A B C ≠ 0 := by
  intro e
  have E := collinear e b c
  have s (i) := congrArg (fun x : ℝ => x^2) (E i)
  have f : (dist A B ^ 2)^2 * dist A C ^ 2 = (dist A C ^ 2)^2 * dist A B ^ 2 := by
    conv_lhs => rhs; rw [coords]
    conv_rhs => rhs; rw [coords]
    linear_combination s 0 + s 1
  have u := pow_ne_zero 2 (dist_ne_zero.mpr ab)
  have w := pow_ne_zero 2 (dist_ne_zero.mpr ac)
  have g : dist A B ^ 2 = dist A C ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero u w)
    linear_combination f
  apply bc
  ext i
  have h := E i
  rw [← g] at h
  exact (sub_left_inj.mp (mul_left_cancel₀ u h)).symm

/-- Twice the signed linear form (B-A) evaluated on a velocity. -/
def form (A B : Plane) (x y : ℝ) :=
  2*((B 0-A 0)*x+(B 1-A 1)*y)

theorem independent (ne : area A B C ≠ 0) (f : form A B x y = 0)
    (g : form A C x y = 0) : x = 0 ∧ y = 0 := by
  unfold form at f g
  have h := mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) ne
  unfold area det at h
  constructor
  · apply (mul_left_cancel₀ h)
    linear_combination (C 1-A 1)*f - (B 1-A 1)*g
  · apply (mul_left_cancel₀ h)
    linear_combination (B 0-A 0)*g - (C 0-A 0)*f

end
end Voronoi.Moving
