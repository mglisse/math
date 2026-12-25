import Voronoi.RowPlanes.Rings

/-!
# From a reference line to intervals in a common direction
-/

namespace Voronoi.RowPlanes

open Finset SpatialTree Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies TwoScales Early RowScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {p : Early.Visit S f U l good x y}

theorem isometry (A : Site R3) : Isometry A.atStation := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,
    ← sub_smul,norm_smul,A.unit,mul_one,Real.norm_eq_abs,Real.dist_eq]

theorem slope {A : Site R3} {N : R3} (v : ‖A.u-N‖ < 1/20) : 1/2 ≤ inner ℝ A.u N := by
  have g := real_inner_le_norm A.u (A.u-N)
  rw [inner_sub_right,A.direction_sq,A.unit] at g
  linarith only [v,g]

def lo (A : Site R3) (N : R3) (s z : ℝ) := inner ℝ (A.atStation s) N - 200*z
def hi (A : Site R3) (N : R3) (s z : ℝ) := inner ℝ (A.atStation s) N + 200*z

theorem gap {A : Site R3} {N : R3} {s t a b : ℝ} (v : ‖A.u-N‖ < 1/20)
    (pa : 0 < a) (pb : 0 < b) (e : s + 512*a < t - 512*b) :
    hi A N s a < lo A N t b := by
  have g := mul_le_mul_of_nonneg_left (slope v) (show 0 ≤ t-s by linarith only [pa,pb,e])
  simp only [hi,lo,Site.atStation,inner_add_left,real_inner_smul_left]
  linarith only [g,pa,pb,e]

theorem between {A : Site R3} {N p : R3} {s a : ℝ} (u : ‖N‖ = 1)
    (pa : 0 < a) (e : dist p (A.atStation s) ≤ 160*a) :
    inner ℝ p N ∈ Set.Ioo (lo A N s a) (hi A N s a) := by
  have g := abs_real_inner_le_norm (p-A.atStation s) N
  rw [inner_sub_left,u,mul_one,← dist_eq_norm,abs_le] at g
  unfold lo hi
  constructor <;> linarith only [g.1,g.2,e,pa]

end
end Voronoi.RowPlanes
