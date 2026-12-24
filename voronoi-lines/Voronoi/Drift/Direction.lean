import Voronoi.Drift.Support

/-!
# Station changes projected on another winner
-/

namespace Voronoi.Drift

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
open Breadth Paths
variable {μ b₁ : ℝ}

private theorem scalar (A : Site R3) (hn : ‖N‖ = 1) (Z : R3) :
    abs (|inner ℝ A.u Z|-|inner ℝ N Z|) ≤ Bundle.gap A.u N * ‖Z‖ := by
  have v := abs_real_inner_le_norm ((A.face N).u-N) Z
  rw [inner_sub_left,Bundle.face_gap A hn] at v
  rw [← (A.face_same N).angle Z]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans v

theorem transverse (p : Measurements S a t) (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i)
    (Z : R3) (ort : inner ℝ (S.L x).u Z = 0) :
    |inner ℝ (S.L y).u Z| ≤ 6*a i*‖Z‖ := by
  obtain ⟨N,hn,v⟩ := p.direction mi
  have e := (scalar (S.L x) hn Z).trans (mul_le_mul_of_nonneg_right (v x mx) (norm_nonneg _))
  rw [ort,abs_zero,zero_sub,abs_neg,abs_abs] at e
  have g := (scalar (S.L y) hn Z).trans (mul_le_mul_of_nonneg_right (v y my) (norm_nonneg _))
  linarith only [e,(le_abs_self _).trans g]

theorem slide_proj (S : Sample R3 χ) (i j) (x) :
    slide S i j x = |inner ℝ (S.L x).u (S.X j-S.X i)| := by
  rw [slide,Travel.length,Travel.step,Site.station,Site.station,inner_sub_right]

theorem early (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    |S.r i*inner ℝ (S.L y).u (normal S i x)| ≤ S.d i := by
  rw [← real_inner_smul_right,residual mi]
  have z : inner ℝ (S.L y).u (S.X i-S.Q i y) = 0 :=
    (S.L y).residual_orth _
  rw [show S.X i-S.Q i x = S.X i-S.Q i y+(S.Q i y-S.Q i x) by abel,
      inner_add_right,z,zero_add]
  exact (Height.z_bound (S.L y).unit _).trans (Aspect.span mi mx my)

end
end Voronoi.Drift
