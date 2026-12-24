import Voronoi.Axial.Chord

/-!
# A two-component approximation at comparison zeros
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- Unit order of magnitude tangent to the normal circle. -/
def cross (f : Frame E) (t : ℝ) := f.T - t • f.N

theorem cross_le (f : Frame E) (a : 0 < t) (b : t ≤ 1) : ‖cross f t‖ ≤ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos a,f.normN,f.normT]
  linarith only [b]

def model (f : Frame E) (t ρ s : ℝ) (i j : Site E) :=
  inner ℝ (gap i j s) f.T • cross f t + (ρ*view f t (i.u-j.u)) • f.e

namespace Pair
variable (P : Pair f t ρ s η ε i j)
include P

theorem approx (z : i.score (point f t ρ s) = j.score (point f t ρ s)) :
    ‖chord f t ρ s i j - model f t ρ s i j‖ ≤ 34*ε*size f t ρ s i j := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (gap i j s + (ρ*view f t (i.u-j.u)) • f.e) _).trans
    ((add_le_add P.diff_size le_rfl).trans ?_)
  have id : gap i j s + (ρ*view f t (i.u-j.u)) • f.e - model f t ρ s i j =
      view f t (gap i j s) • f.N + inner ℝ (gap i j s) f.e • f.e := by
    conv_lhs => lhs; lhs; rw [f.split (gap i j s)]
    unfold model cross view
    module
  rw [id]
  refine (add_le_add le_rfl (norm_add_le ..)).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,f.normN,f.norme,mul_one]
  linarith only [P.gap_small,P.tie z,mul_le_mul_of_nonneg_right P.ht (mul_pos P.toStrip.pe P.pos).le]

end Pair

end
end Voronoi.Axial
