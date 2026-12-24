import Voronoi.Flip.Plane

/-!
# Projections onto the lines representing the affine functions
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

theorem projected (f : Frame R3) (y s : ℝ) (X : R3) :
    inner ℝ (inward f s) ((line f y s).foot X) = y / length s := by
  have p := perpendicular f s
  rw [Site.foot,Site.atStation,inner_add_right,real_inner_smul_right]
  change inner ℝ (inward f s) ((y / length s) • inward f s) +
    _ * inner ℝ (inward f s) (tangent f s) = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,in_unit,p]
  ring

def lines (f : Frame R3) (a b : ι → ℝ) (s : ℝ) (i : ι) :=
  line f (s*a i) (s*b i)

theorem distinct (f : Frame R3) (b : ι → ℝ) (inj : Function.Injective a) (ps : 0 < s) :
    Arbitrary.Distinct (lines f a b s) := by
  intro i j ne X eq
  by_cases e : s*b i = s*b j
  · have c := projected f (s*a i) (s*b i) X
    unfold lines at eq
    rw [eq,e,projected] at c
    exact (ne (inj (mul_left_cancel₀ ps.ne'
      ((div_left_inj' (length_pos _).ne').mp c.symm)))).elim
  · exact separate e _

def pt (f : Frame R3) (x y r : ℝ) := r • f.N + y • f.T + x • f.e

theorem residual (f : Frame R3) (x y r A s : ℝ) :
    (line f A s).residual (pt f x y r) =
    r • f.N + ((y-s*x-A) / length s) • inward f s := by
  have h : (line f A s).station (pt f x y r) = (length s)⁻¹*(s*y+x) := by
    change inner ℝ (tangent f s) (pt f x y r) = _
    simp [pt,tangent,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      f.Te,f.normT,f.norme]
    ring
  rw [Site.residual,Site.foot,h,Site.atStation]
  have l := length_pos s
  simp only [pt,line,tangent,inward]
  match_scalars
  all_goals field_simp
  all_goals try rw [length_sq]
  all_goals ring

theorem location (f : Frame R3) (s g r : ℝ) :
    ‖r • f.N + g • inward f s‖^2 = r^2+g^2 := by
  simp [norm_add_sq_real,real_inner_smul_right,real_inner_smul_left,level,norm_smul,
    f.normN,in_unit]

end
end Voronoi.Flip
