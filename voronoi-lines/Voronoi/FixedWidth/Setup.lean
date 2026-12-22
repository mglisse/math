import Voronoi.Travel.Sign
import Voronoi.Paths.Force

/-!
# Two observations compared in units of one transverse width
-/

namespace Voronoi.FixedWidth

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
variable {e a : ℝ} {M₀ N₀ U₀ Z₀ F₀ V₀ : R3}

/-- The gap in normal directions is so large that the curvature errors
on length e are paid for by one transverse width. -/
structure Large (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) (H e : ℝ) : Prop where
  first : i ∈ S.M
  second : j ∈ S.M
  left : x ∈ i
  right : y ∈ j
  pos : 0 < H
  le : H ≤ S.d i
  width : ∀ a ∈ i, ∀ b ∈ i, ‖(S.L a).residual (S.Q i b)‖ ≤ 2*H
  short : 1000000*S.d i ≤ e
  small : 1000000*‖S.Q j y-S.Q i x‖ ≤ e
  cost : e^2 ≤ S.r i*(H*‖normal S i x-normal S j y‖)
  cost' : e^2 ≤ S.r j*(H*‖normal S i x-normal S j y‖)

theorem loss (m : i ∈ S.M) (h : x ∈ i) (a : u ∈ i) (b : v ∈ i) :
    let P := (S.L u).foot (S.Q i v)
    ‖P-S.Q i x‖ ≤ 2*S.d i ∧
      S.r i * |inner ℝ (normal S i x) (P-S.Q i x)| ≤ 2*(S.d i)^2 := by
  intro P
  have p : ‖P-S.Q i u‖ ≤ S.d i := by
    have d := Aspect.station (S.L u) (S.Q i v) (S.Q i u)
    change ‖P-(S.L u).atStation ((S.L u).station ((S.L u).atStation _))‖ ≤ _ at d
    rw [Site.station_at] at d
    exact d.trans (Aspect.span m a b)
  have f : ‖P-S.Q i x‖ ≤ 2*S.d i := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub P (S.Q i u) (S.Q i x),p,Aspect.span m h a]
  refine ⟨f,?_⟩
  have q : 2*S.r i * inner ℝ (normal S i x) (P-S.Q i x) =
    ‖P-S.Q i x‖^2 - ‖P-S.Q i u‖^2 := Aspect.loss m h a _
  rw [← abs_of_pos (S.positive_r _ m),← abs_mul,abs_le]
  constructor <;> linarith only [q,sq_nonneg (S.d i),sq_nonneg ‖P-S.Q i x‖,sq_nonneg ‖P-S.Q i u‖,
    pow_le_pow_left₀ (norm_nonneg _) p 2,pow_le_pow_left₀ (norm_nonneg _) f 2]

namespace Large
variable (h : Large S i j x y H e)
include h

theorem pe : 0 < e := by linarith only [h.short,S.positive_d _ h.first]

theorem budget : 0 < H*‖normal S i x-normal S j y‖ :=
  pos_of_mul_pos_right ((sq_pos_of_pos h.pe).trans_le h.cost) (S.positive_r _ h.first).le

theorem bearing (a : u ∈ i) :
    1000000*e*|inner ℝ (S.L u).u (normal S i x)| ≤ H*‖normal S i x-normal S j y‖ := by
  have b := abs_real_inner_le_norm (S.L u).u (S.Q i u-S.Q i x)
  rw [(S.L u).unit,one_mul] at b
  have f := (b.trans (Aspect.span h.first h.left a))
  rw [← Travel.tangent h.first x u,abs_mul,abs_of_pos (S.positive_r _ h.first)] at f
  apply le_of_mul_le_mul_left _ (S.positive_r _ h.first)
  linarith only [h.cost,mul_le_mul_of_nonneg_right h.short h.pe.le,
    mul_le_mul_of_nonneg_left f h.pe.le]

theorem loss_bound (a : u ∈ i) (b : v ∈ i) :
    1000000*|inner ℝ (normal S i x) ((S.L u).foot (S.Q i v)-S.Q i x)| ≤
      H*‖normal S i x-normal S j y‖ := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ h.first)
  linarith only [h.cost,(loss h.first h.left a b).2,
    pow_le_pow_left₀ (by linarith only [S.positive_d _ h.first] : 0 ≤ 1000000*S.d i)
      h.short 2,sq_nonneg (S.d i)]

end Large

end
end Voronoi.FixedWidth
