import Voronoi.Chords.Base
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The scalar triple product of a pair of lines
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

open scoped Matrix

def triple (u v w : R3) := w.ofLp ⬝ᵥ (u.ofLp ⨯₃ v.ofLp)

theorem dot_real (u v : R3) : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem triple_perm (u v w : R3) : triple u v w = triple v w u :=
  triple_product_permutation _ _ _

theorem triple_swap (u v w : R3) : triple v u w = -triple u v w := by
  unfold triple
  rw [← cross_anticomm,dotProduct_neg]

theorem triple_sub (u v w z : R3) : triple u v (w-z) = triple u v w - triple u v z :=
  sub_dotProduct _ _ _

theorem triple_add (u v w z : R3) : triple u v (w+z) = triple u v w + triple u v z :=
  add_dotProduct _ _ _

theorem triple_scale (u v w : R3) (a : ℝ) : triple u v (a • w) = a * triple u v w :=
  smul_dotProduct _ _ _

/-- Binet-Cauchy with the common factor u cross v, expanded with
the vector triple product identity. -/
theorem triple_dot (a : ‖U‖ = 1) (b : ‖V‖ = 1) (W X : R3) :
    triple U V W * triple U V X =
      (1-inner ℝ U V^2)*inner ℝ W X - inner ℝ U W * inner ℝ U X -
        inner ℝ V W * inner ℝ V X + inner ℝ U V *
          (inner ℝ V W * inner ℝ U X + inner ℝ U W * inner ℝ V X) := by
  let n := U.ofLp ⨯₃ V.ofLp
  have t := cross_dot_cross n W.ofLp n X.ofLp
  have eu : U.ofLp ⬝ᵥ U.ofLp = 1 := by rw [← dot_real,real_inner_self_eq_norm_sq,a,one_pow]
  have ev : V.ofLp ⬝ᵥ V.ofLp = 1 := by rw [← dot_real,real_inner_self_eq_norm_sq,b,one_pow]
  rw [dotProduct_comm n X.ofLp] at t
  unfold n at t
  rw [cross_cross_eq_smul_sub_smul,cross_cross_eq_smul_sub_smul,cross_dot_cross] at t
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,eu,ev,dotProduct_comm V.ofLp U.ofLp] at t
  simp only [dot_real,triple]
  linarith only [t]

/-- A number attached to a pair, independent of the chosen origin. -/
def volume (S : Sample R3 χ) (x z : S.label) :=
  |triple (S.L x).u (S.L z).u ((S.L z).p-(S.L x).p)|

theorem volume_shift (S : Sample R3 χ) (O : R3) :
    volume (S.inUnits O one_pos) = volume S := by
  funext x z
  change |triple (S.L x).u (S.L z).u
    ((1:ℝ)⁻¹ • ((S.L z).foot O-O) - (1:ℝ)⁻¹ • ((S.L x).foot O-O))| = _
  rw [inv_one,one_smul,one_smul,sub_sub_sub_cancel_right]
  unfold Site.foot Site.atStation volume
  simp only [triple_sub,triple_add,triple_scale]
  simp only [triple,dot_self_cross,dot_cross_self,mul_zero,add_zero]

end
end Voronoi.Chords
