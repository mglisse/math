import Voronoi.Exponent.Grouping

/-!
# Putting a width in the radius of a vector
-/

namespace Voronoi.Width

open Finset Exponent
open scoped Classical
noncomputable section

variable {ι E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Finset ι} {X : ι → E} {a : ι → ℝ} {D : ℝ} {g : ι → ι} {c : ι → β}
variable {i j : ι}

omit [NormedSpace ℝ E] in
/-- No width classes are needed when all widths are in one band. -/
theorem one_band (X : ι → E) (p : 0 < D) (band : ∀ i ∈ A, D ≤ a i ∧ a i ≤ 2*D) :
    Grouping.Spacing A X a (fun _ => 2*D) := by
  refine ⟨fun _ _ => by positivity,fun _ h => (band _ h).2,
    fun _ _ _ _ => le_add_of_nonneg_right dist_nonneg,?_⟩
  intro i hi j _ t _
  linarith only [t,(band _ hi).1,p]

def radial (X : ι → E) (a : ι → ℝ) (i : ι) := (1+a i) • X i

theorem stretch (unit : ‖X i‖ = 1) (pos : 0 < a i) :
    ‖radial X a i‖ = 1+a i := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [pos]),unit,mul_one]

theorem dev (unit : ‖X i‖ = 1) (pos : 0 < a i) :
    dist (X i) (radial X a i) = a i := by
  rw [dist_comm,dist_eq_norm,radial,add_smul,one_smul,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos pos,unit,mul_one]

/-- At the new positions, the width is 1-Lipschitz. -/
theorem radial_spacing (unit : ∀ i ∈ A, ‖X i‖ = 1) (pos : ∀ i ∈ A, 0 < a i) :
    Grouping.Spacing A (radial X a) a a := by
  have lip (i) (hi : i ∈ A) (j) (hj : j ∈ A) :
      a i ≤ a j + dist (radial X a i) (radial X a j) := by
    have e := norm_sub_norm_le (radial X a i) (radial X a j)
    rw [dist_eq_norm]
    rw [stretch (unit _ hi) (pos _ hi),stretch (unit _ hj) (pos _ hj)] at e
    linarith only [e]
  refine ⟨pos,fun _ _ => le_rfl,lip,?_⟩
  intro i hi j _ near m
  linarith only [near,m,pos i hi]

variable (G : Grouping.Groups A (radial X a) a g c)
include G

theorem held (unit : ∀ i ∈ A, ‖X i‖ = 1) (pos : ∀ i ∈ A, 0 < a i) (hi : i ∈ A) :
    dist (X i) (radial X a (g i)) ≤ 3*a i := by
  linarith only [dist_triangle (X i) (radial X a i) (radial X a (g i)),
    dev (unit _ hi) (pos _ hi),G.close _ hi]

theorem at_anchor (unit : ∀ i ∈ A, ‖X i‖ = 1) (pos : ∀ i ∈ A, 0 < a i)
    (hi : i ∈ A) (hj : j ∈ A) (e : radial X a (g i) = radial X a (g j)) :
    dist (X i) (X (g j)) ≤ 4*a i := by
  have o := G.mem j hj
  have r := congrArg norm e
  rw [stretch (unit _ (G.mem i hi)) (pos _ (G.mem i hi)),stretch (unit _ o) (pos _ o)] at r
  have z := held G unit pos hi
  rw [e] at z
  linarith only [dist_triangle_right (X i) (X (g j)) (radial X a (g j)),
    z,r,G.minimal i hi,dev (unit _ o) (pos _ o)]

/-- A representative at a positive distance already bounds both widths. -/
theorem widths (hi : i ∈ A) (hj : j ∈ A) (eq : c i = c j)
    (lt : 0 < dist (radial X a (g i)) (radial X a (g j))) :
    a i ≤ 4*dist (radial X a (g i)) (radial X a (g j)) ∧
    a j ≤ 4*dist (radial X a (g i)) (radial X a (g j)) := by
  have ne : g i ≠ g j := fun e => lt.ne' (by rw [e,dist_self])
  exact ⟨(G.apart i hi j hj eq ne).1,
    by rw [dist_comm]; exact (G.apart j hj i hi eq.symm ne.symm).1⟩

theorem bearing (unit : ∀ i ∈ A, ‖X i‖ = 1) (pos : ∀ i ∈ A, 0 < a i)
    (hi : i ∈ A) (hj : j ∈ A) {t : ℝ} (e : t = dist (radial X a (g i)) (radial X a (g j))) :
    t - (3*a i+a j) ≤ dist (X i) (X (g j)) ∧ dist (X i) (X (g j)) ≤ t + (3*a i+a j) := by
  have h := held G unit pos hi
  have m := G.mem j hj
  have u := dev (unit _ m) (pos _ m)
  have f := abs_le.mp (abs_dist_sub_le (radial X a (g i)) (X i) (radial X a (g j)))
  have b := abs_le.mp (abs_dist_sub_le (radial X a (g j)) (X (g j)) (X i))
  rw [dist_comm (radial X a (g i)) (X i)] at f
  rw [dist_comm _ (X i),dist_comm _ (X i),dist_comm (radial X a (g j)) (X (g j))] at b
  constructor <;> linarith only [e,h,u,G.minimal j hj,f.1,f.2,b.1,b.2]

end
end Voronoi.Width
