import Voronoi.Travel.Thin

/-!
# A change of radius with a small turn forces a large change of station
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

structure Visit (S : Sample R3 χ) (T : ℝ) (i j : Finset S.label) (x : S.label) : Prop where
  first : i ∈ S.M
  last : j ∈ S.M
  a : x ∈ i
  b : x ∈ j
  far : 10000000000000000*S.r i ≤ S.r j
  close : 1000*S.r i*‖normal S i x-normal S j x‖ ≤ T
  span : ‖S.Q j x-S.Q i x‖ ≤ T

def step (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) :=
  (S.L x).station (S.X j)-(S.L x).station (S.X i)

theorem travel (S : Sample R3 χ) (i j) (x) :
    S.Q j x - S.Q i x = step S i j x • (S.L x).u := by
  simp only [Sample.Q,Site.foot,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,step]

theorem length (S : Sample R3 χ) (i j) (x) : ‖S.Q j x-S.Q i x‖ = |step S i j x| := by
  rw [travel,norm_smul,(S.L x).unit,mul_one,Real.norm_eq_abs]

structure Arm (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) : Prop where
  mem : y ∈ i
  big : S.d i ≤ 2*‖S.Q i y-S.Q i x‖

theorem arm (m : i ∈ S.M) (x : S.label) : ∃ y, Arm S i x y := by
  obtain ⟨y,h,g⟩ := distant m x
  exact ⟨y,h,g⟩

namespace Visit
variable (p : Thin S T) (g : Visit S T i j x) (h : Arm S i x y)
include p g h

theorem pressure : 1000000000000000*S.d i^2 ≤
    2*S.r j*inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
  have b := p.transverse g.first g.a h.mem g.close
  rw [inner_sub_left] at b
  have a : S.d i^2 ≤ (2*‖S.Q i y-S.Q i x‖)^2 :=
    pow_le_pow_left₀ (S.positive_d _ g.first).le h.big _
  have f : S.d i^2 ≤ 10*S.r i*inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
    linarith only [a,b,chord g.first g.a h.mem,sq_nonneg (S.d i)]
  have l := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans f)
    (show 0 < 10*S.r i from mul_pos (by norm_num) (S.positive_r _ g.first))
  linarith only [f,mul_le_mul_of_nonneg_right g.far l,sq_nonneg (S.d i)]

theorem far_shift : 1000000*S.d i ≤ |step S i j x| := by
  have t := support g.last g.b i y
  have e : inner ℝ (normal S j x) (S.Q i y-S.Q j x) =
      inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
    rw [← sub_sub_sub_cancel_right (S.Q i y) (S.Q j x) (S.Q i x),inner_sub_right,
      real_inner_comm (S.Q j x-S.Q i x),orth_foot,sub_zero]
  rw [e] at t
  have c := norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q i x) (S.Q j x)
  rw [norm_sub_rev (S.Q i x) (S.Q j x),length] at c
  have d : 1000001*S.d i ≤ ‖S.Q i y-S.Q j x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [g.pressure p h,t,sq_nonneg (S.d i)]
  linarith only [d,c,Aspect.span g.first g.a h.mem]

theorem away : step S i j x * inner ℝ (S.L y).u (normal S j x) < 0 := by
  let s := step S i j x
  have a := Aspect.test_shift g.last g.b y i s
  have e : S.Q i y-S.Q j x+s • (S.L y).u =
      (S.Q i y-S.Q i x)+s • ((S.L y).u-(S.L x).u) := by
    rw [smul_sub,show s • (S.L x).u = S.Q j x-S.Q i x from (travel ..).symm]
    abel
  have l := S.positive_d _ g.first
  have b : ‖S.Q i y-S.Q j x+s • (S.L y).u‖ ≤ 9*S.d i := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have w : |s| ≤ T := (length S i j x).symm.trans_le g.span
    have d := (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans (p.lines _ g.first _ h.mem _ g.a)
    linarith only [d,Aspect.span g.first g.a h.mem]
  have z := a.trans (pow_le_pow_left₀ (norm_nonneg _) b 2)
  rw [e,inner_add_right,real_inner_smul_right,inner_sub_right _ (S.L y).u,real_inner_comm (S.L y).u,
    real_inner_comm (S.L x).u,normal_orth] at z
  change s * _ < _
  by_contra! h₁
  linarith only [z,g.pressure p h,mul_nonneg (S.positive_r _ g.last).le h₁,sq_pos_of_pos l]

end Visit

end
end Voronoi.Travel
