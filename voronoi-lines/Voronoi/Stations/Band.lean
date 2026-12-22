import Voronoi.Stations.Plan

/-!
# A close label orders the radius bands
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

/-- A large radius increase suffices in either test. Otherwise use a
pressure gap with separation in case the bands agree. -/
def Earlier (S : Sample R3 χ) (J : ℝ) (B : Data S.label) (i j : Finset S.label) :=
  (10000000000000000*B.time i ≤ B.diam j ∧
    (Guard.band S i = Guard.band S j → ∀ x ∈ i, x ∈ j →
      J*B.diam i ≤ ‖S.Q i x-S.Q j x‖ ∨ J*(B.time i/2) ≤ S.r i*‖normal S i x-normal S j x‖)) ∨
    J*S.r i ≤ S.r j

structure Check (S : Sample R3 χ) (J : ℝ) (B : Data S.label) (i j : Finset S.label)
    (x : S.label) (e : Bool) : Prop where
  mem : i ∈ S.M
  last : j ∈ S.M
  a : x ∈ i
  b : x ∈ j
  first : B.code i x = e
  next : B.code j x = e
  small : 10*‖S.Q j x-S.Q i x‖ ≤ B.diam i
  small' : 10*‖S.Q i x-S.Q j x‖ ≤ B.diam j
  earlier : Earlier S J B i j

theorem Turn.strict {b : Frame R3} (v : Turn S i j x b E) (r : 0 < S.r i) (d : 0 < E) :
    value S b j x < value S b i x := by
  have t := pos_of_mul_pos_right (d.trans_le v.amount) (mul_pos (by norm_num) r).le
  linarith only [v.angle,t]

namespace Check
variable (o : Check S J B i j x u₀) (p₀ : Board S c ε η J B)
include o p₀

theorem response (u : Large (S.r i) (S.r j) (B.time i) ‖normal S i x-normal S j x‖) :
    Turn S i j x (Angular.axes B.frame u₀) (B.length i) := by
  rw [← o.first]
  exact p₀.answer _ o.mem _ o.a _ o.last o.b o.small u

theorem increase (g : J*S.r i ≤ S.r j) :
    Turn S i j x (Angular.axes B.frame u₀) (B.length i) :=
  o.response p₀ (.inl (by linarith only [g,S.positive_r _ o.mem,
    mul_le_mul_of_nonneg_right p₀.big (S.positive_r _ o.mem).le]))

theorem band : Guard.band S i ≤ Guard.band S j := by
  by_contra! deny
  have d := p₀.bands _ o.last _ o.mem deny
  have l := S.positive_r _ o.last
  have r := S.positive_r _ o.mem
  have h : 1000000*S.r j ≤ S.r i := by
    linarith only [d,l,mul_le_mul_of_nonneg_right p₀.big l.le]
  have z := p₀.answer _ o.last _ o.b _ o.mem o.a o.small' (.inl h)
  rw [o.next] at z
  have a := z.amount
  rw [norm_sub_rev] at a
  have f := o.earlier.resolve_right
    (by linarith only [r,l,h,mul_le_mul_of_nonneg_right p₀.big r.le])
  have n : 1000000000*B.time i ≤ S.r j*‖normal S i x-normal S j x‖ := by
    linarith only [a,p₀.first _ o.last,f.1,p₀.pt o.mem]
  have u := o.response p₀ (.inr ⟨n.trans (mul_le_mul_of_nonneg_right
    (by linarith only [l,h]) (norm_nonneg _)),n⟩)
  exact (u.strict r (p₀.pl o.mem)).not_ge (z.strict l (p₀.pl o.last)).le

theorem radius : S.r i ≤ 2*S.r j := by
  rcases (o.band p₀).eq_or_lt with e|e
  · exact within_band o.mem o.last e
  linarith only [p₀.bands _ o.mem _ o.last e,mul_le_mul_of_nonneg_right p₀.big
    (S.positive_r _ o.mem).le,S.positive_r _ o.mem]

theorem separated (eq : Guard.band S i = Guard.band S j) :
    100000000000*B.time i ≤ S.r i*‖normal S i x-normal S j x‖ := by
  have h : ‖S.Q i x-S.Q j x‖ < J*B.diam i := by
    rw [norm_sub_rev]
    linarith only [p₀.pd o.mem,o.small,mul_le_mul_of_nonneg_right p₀.big (p₀.pd o.mem).le]
  have r := S.positive_r _ o.mem
  have v := within_band o.last o.mem eq.symm
  have f := o.earlier.resolve_right (by linarith only [r,v,mul_le_mul_of_nonneg_right p₀.big r.le])
  have l := (f.2 eq _ o.a o.b).resolve_left h.not_ge
  linarith only [l,p₀.pt o.mem,mul_le_mul_of_nonneg_right p₀.big (p₀.pt o.mem).le]

/-- In a single radius band separation already supplies the large
angle at the pressure of the earlier root. -/
theorem turn : Turn S i j x (Angular.axes B.frame u₀) (B.length i) := by
  rcases (o.band p₀).eq_or_lt with e|e
  · have u := o.separated p₀ e
    have d := p₀.pt o.mem
    have h := mul_le_mul_of_nonneg_right (o.radius p₀) (norm_nonneg (normal S i x-normal S j x))
    exact o.response p₀ (.inr ⟨by linarith only [u,d],by linarith only [u,d,h]⟩)
  exact o.increase p₀ (p₀.bands _ o.mem _ o.last e)

end Check

end
end Voronoi.Stations
