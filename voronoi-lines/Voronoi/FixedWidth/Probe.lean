import Voronoi.FixedWidth.Slack

/-!
# One transverse test point for a prescribed contact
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

structure Probe (S : Sample R3 χ) (i : Finset S.label) (x : S.label) (H : ℝ) (P : R3) : Prop where
  point : ∃ u ∈ i, ∃ v ∈ i, P = (S.L u).foot (S.Q i v)
  across : H ≤ 4*‖Height.h (S.L x).u (P-S.Q i x)‖

theorem probe
    (tiny : ∀ u ∈ i, ‖(S.L x).u-(S.L u).u‖ ≤ 1/1000)
    (wide : ∃ u ∈ i, ∃ v ∈ i, H ≤ ‖(S.L u).residual (S.Q i v)‖) :
    ∃ P, Probe S i x H P := by
  obtain ⟨u,l,v,k,a⟩ := wide
  have y := (S.L u).residual_orth (S.Q i v)
  let U := (S.L x).u
  let R := (S.L u).residual (S.Q i v)
  have lower : ‖R‖ ≤ 2*‖Height.h U R‖ := by
    have q := (abs_real_inner_le_norm (U-(S.L u).u) R).trans
      (mul_le_mul_of_nonneg_right (tiny _ l) (norm_nonneg R))
    change inner ℝ (S.L u).u R = 0 at y
    rw [inner_sub_left,y,sub_zero] at q
    have t := norm_add_le (Height.h U R) (Height.z U R • U)
    rw [Height.split,norm_smul,show ‖U‖ = 1 from (S.L x).unit,mul_one,
      Real.norm_eq_abs,Height.alt] at t
    linarith only [t,q,norm_nonneg R]
  let d := fun y => (S.L y).foot (S.Q i v)-S.Q i x
  have e : d v - d u = R := by
    unfold d
    rw [sub_sub_sub_cancel_right]
    change (S.L v).atStation ((S.L v).station ((S.L v).atStation _)) - _ = _
    rw [Site.station_at]
    rfl
  have w := norm_sub_le (Height.h U (d v)) (Height.h U (d u))
  rw [← map_sub,e] at w
  change H ≤ ‖R‖ at a
  rcases le_total ‖Height.h U (d u)‖ ‖Height.h U (d v)‖ with b|b
  · exact ⟨_,⟨v,k,v,k,rfl⟩,show H ≤ 4*‖Height.h U (d v)‖ from by linarith only [a,w,b,lower]⟩
  exact ⟨_,⟨u,l,v,k,rfl⟩,show H ≤ 4*‖Height.h U (d u)‖ from by linarith only [a,w,b,lower]⟩
namespace Match
variable (h : Match S i j x y H e)
include h

theorem projected (a : u ∈ i) (b : v ∈ i) :
    1000000 * inner ℝ (normal S j y) ((S.L u).foot (S.Q i v)-S.Q i x) ≤
      11 * (H*‖normal S i x-normal S j y‖) := by
  let P := (S.L u).foot (S.Q i v)
  let B := H*‖normal S i x-normal S j y‖
  have small : 1000000*‖P-S.Q j y‖ ≤ 3*e := by
    have f := h.small
    rw [norm_sub_rev] at f
    have d : ‖P-S.Q i x‖ ≤ 2*S.d i := (loss h.first h.left a b).1
    linarith only [d,h.short,f,norm_sub_le_norm_sub_add_norm_sub P (S.Q i x) (S.Q j y)]
  have t : 2*S.r j*inner ℝ (normal S j y) (P-S.Q j y) ≤ ‖P-S.Q j y‖^2 :=
    Aspect.test h.second h.right u ((S.L u).station (S.Q i v))
  have p : 1000000*inner ℝ (normal S j y) (P-S.Q j y) ≤ B := by
    apply le_of_mul_le_mul_left _ (S.positive_r _ h.second)
    have c := pow_le_pow_left₀ (by positivity) small 2
    have d : e^2 ≤ S.r j*B := h.cost'
    linarith only [d,t,c,sq_nonneg e]
  rw [show P-S.Q j y = (P-S.Q i x)-(S.Q j y-S.Q i x) by abel,inner_sub_right] at p
  have l : 1000000*inner ℝ (normal S j y) (S.Q j y-S.Q i x) ≤ 10*B := h.slack
  change 1000000 * inner ℝ (normal S j y) (P-S.Q i x) ≤ 11*B
  linarith only [p,l]

end Match

end
end Voronoi.FixedWidth
