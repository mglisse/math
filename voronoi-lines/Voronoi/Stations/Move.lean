import Voronoi.Stations.Band

/-!
# Changing the measured contact at two nearby pairs
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
variable {u₀ v₀ : Bool} {B : Data S.label}

structure Move (S : Sample R3 χ) (b : Frame R3) (E : ℝ)
    (i : Finset S.label) (x : S.label) (j : Finset S.label) (z : S.label) : Prop where
  turn : ‖normal S i x-normal S j z‖ ≤ 2*(value S b i x-value S b j z)
  margin : E ≤ 200*S.r i*(value S b i x-value S b j z)

theorem Move.ordered (v : Move S b E i x j z) (m : i ∈ S.M) (pos₀ : 0 < E)
    (h : 1000*c ≤ 1) (u : 0 < c) (l : w i ≤ E) : OrderAt S b c w i x j z := by
  have r := S.positive_r _ m
  rw [orderAt_iff,div_le_iff₀' (by positivity : 0 < 4*S.r i)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h pos₀.le,mul_le_mul_of_nonneg_left l u.le,
      v.margin,pos₀]
  linarith only [v.turn,mul_le_mul_of_nonneg_right h (norm_nonneg (normal S i x-normal S j z)),
    norm_nonneg (normal S i x-normal S j z)]

theorem Move.strict (v : Move S b E i x j z) (m : i ∈ S.M) (d : 0 < E) :
    value S b j z < value S b i x :=
  sub_pos.mp (pos_of_mul_pos_right (d.trans_le v.margin)
    (mul_pos (by norm_num) (S.positive_r _ m)).le)

theorem Move.agree (v : Move S (Angular.axes b u₀) E i x j z)
    (v' : Move S (Angular.axes b v₀) E i x j z) (m : i ∈ S.M) (d : 0 < E) : u₀ = v₀ := by
  have l := v.strict m d
  have h := v'.strict m d
  cases u₀ <;> cases v₀ <;> first | rfl |
    (simp only [Angular.axes,Bool.false_eq_true,if_false,if_true,value,Frame.flip,
      inner_neg_right] at l h; linarith only [l,h])

theorem Turn.move (v : Turn S i j x b E) (m : i ∈ S.M) :
    Move S b E i x j x := by
  have r := S.positive_r _ m
  exact ⟨by linarith only [v.angle,norm_nonneg (normal S i x-normal S j x)],
    by linarith only [v.amount,mul_le_mul_of_nonneg_left v.angle r.le,
      mul_nonneg r.le (norm_nonneg (normal S i x-normal S j x))]⟩

theorem Turn.replace (v : Turn S i j y b E) (m : i ∈ S.M) (l : j ∈ S.M)
    (radius : S.r i ≤ 2*S.r j) (d : 0 < E)
    (a₀ : 100000*‖S.Q i y-S.Q i x‖ ≤ E)
    (a₁ : 100000*‖S.Q j y-S.Q j z‖ ≤ E) : Move S b E i x j z := by
  have r := S.positive_r _ m
  have w : 100000*S.r i*‖normal S i y-normal S i x‖ ≤ E := by
    rw [mul_assoc,same_station m,norm_sub_rev]
    exact a₀
  have u : 100000*S.r i*‖normal S j z-normal S j y‖ ≤ 2*E := by
    have e := same_station l z y
    linarith only [e,a₁,mul_le_mul_of_nonneg_right radius (norm_nonneg (normal S j z-normal S j y))]
  have e := mul_le_mul_of_nonneg_left (val_le b (S:=S) i i y x) r.le
  have f₁ := mul_le_mul_of_nonneg_left (val_le b (S:=S) j j z y) r.le
  have h := mul_le_mul_of_nonneg_left v.angle r.le
  refine ⟨?_,by linarith only [h,v.amount,d,e,f₁,w,u]⟩
  have bound : ‖normal S i x-normal S j z‖ ≤ ‖normal S i y-normal S i x‖ +
      ‖normal S i y-normal S j y‖ + ‖normal S j z-normal S j y‖ := by
    let a := normal S i x
    let t := normal S i y
    let f := normal S j y
    let c := normal S j z
    linarith only [norm_sub_le_norm_sub_add_norm_sub a t c,
      norm_sub_le_norm_sub_add_norm_sub t f c,norm_sub_rev a t,norm_sub_rev c f]
  apply le_of_mul_le_mul_left _ r
  linarith only [mul_le_mul_of_nonneg_left bound r.le,h,d,v.amount,e,f₁,w,u]

end
end Voronoi.Stations
