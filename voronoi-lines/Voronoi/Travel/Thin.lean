import Voronoi.Paths.Measurements

/-!
# A common upper bound for the diameters below all pressure scales
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}

structure Thin (S : Sample R3 χ) (T : ℝ) : Prop where
  pos : 0 < T
  little : ∀ i ∈ S.M, 1000000*S.d i ≤ T
  width : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    T*‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ S.d i^2
  lines : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    T*‖(S.L x).u-(S.L y).u‖ ≤ 8*S.d i

namespace Thin
variable (p : Thin S T)
include p

theorem sub (b : I ⊆ S.M) : Thin (S.within I b) T :=
  ⟨p.pos,fun _ m => p.little _ (b m),fun _ m => p.width _ (b m),fun _ m => p.lines _ (b m)⟩

theorem short (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i) :
    100*‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ S.d i := by
  apply le_of_mul_le_mul_left _ p.pos
  linarith only [p.width _ m _ h _ l,
    mul_le_mul_of_nonneg_right (p.little _ m) (S.positive_d _ m).le,sq_nonneg (S.d i)]

theorem transverse (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i)
    (close : 1000*S.r i*‖normal S i x-normal S j x‖ ≤ T) :
    1000*S.r i*inner ℝ (normal S i x-normal S j x) (S.Q i y-S.Q i x) ≤ S.d i^2 := by
  let V := Height.h (S.L x).u (S.Q i y-S.Q i x)
  have e := (mul_le_mul_of_nonneg_right close (norm_nonneg V)).trans (p.width _ m _ h _ l)
  have b := real_inner_le_norm (normal S i x-normal S j x) V
  dsimp only [V] at b e
  rw [Height.horizontal] at e
  rw [Height.horizontal,inner_sub_right,real_inner_smul_right,
    real_inner_comm (S.L x).u,inner_sub_right (S.L x).u,normal_orth,normal_orth] at b
  linarith only [e,mul_le_mul_of_nonneg_left b (S.positive_r _ m).le]

theorem parallel (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i)
    (close : 1000*S.r i*‖normal S i x-normal S j x‖ ≤ T) :
    1000*S.r i*|inner ℝ (S.L y).u (normal S i x)-inner ℝ (S.L y).u (normal S j x)|
      ≤ 8*S.d i := by
  have e := (mul_le_mul_of_nonneg_right close (norm_nonneg ((S.L y).u-(S.L x).u))).trans
    (p.lines _ m _ l _ h)
  have b := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (normal S i x-normal S j x)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth,normal_orth,sub_self,sub_zero] at b
  linarith only [e,mul_le_mul_of_nonneg_left b (S.positive_r _ m).le]

theorem station (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i)
    (large : S.d i ≤ 2*‖S.Q i y-S.Q i x‖) :
    S.d i ≤ 3*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)| := by
  have u := Height.split (S.L y).u (S.Q i x-S.Q i y)
  have v := norm_add_le (Height.h (S.L y).u (S.Q i x-S.Q i y))
    (Height.z (S.L y).u (S.Q i x-S.Q i y) • (S.L y).u)
  rw [u,norm_smul,(S.L y).unit,mul_one,Real.norm_eq_abs,norm_sub_rev,Height.alt] at v
  rw [← neg_sub (S.Q i x),inner_neg_right,abs_neg]
  linarith only [v,p.short m l h,large,S.positive_d _ m]

end Thin

theorem distant (m : i ∈ S.M) (x : S.label) :
    ∃ y ∈ i, S.d i ≤ 2*‖S.Q i y-S.Q i x‖ := by
  obtain ⟨y,z,g,r⟩ := Bundle.achieved m
  rw [dist_eq_norm] at r
  have b := norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q i x) (S.Q i z)
  by_cases a : S.d i ≤ 2*‖S.Q i y-S.Q i x‖
  · exact ⟨y,g.left,a⟩
  refine ⟨z,g.right,?_⟩
  rw [norm_sub_rev (S.Q i x) (S.Q i z)] at b
  linarith only [a,b,r]

end
end Voronoi.Travel
