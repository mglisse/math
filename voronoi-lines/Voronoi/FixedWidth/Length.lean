import Voronoi.FixedWidth.Borrow
import Voronoi.Paths.Assign

/-!
# Transverse and longitudinal budgets for a reduced diameter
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
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

/-- Fraction of the starting diameter reported at the end of a nonempty path. -/
def fraction (δ : ℝ) := δ/1000000

/-- The pressure used for graph comparisons after growing the groups. -/
def pressure (H d : ℝ) := d^2/H/2

/-- The pressure used while constructing paths, before reducing the diameter. -/
def travel (H δ d : ℝ) := d*(fraction δ*d)/H

def Range (S : Sample R3 χ) (a : Finset S.label → ℝ) (H : ℝ) :=
  ∀ i ∈ S.M, H ≤ a i*S.d i ∧ a i*S.d i ≤ 2*H

structure Data (S : Sample R3 χ) (c ε η J H δ : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Group S c J a t where
  setup : Setup c ε η J
  choice : 128000000*c ≤ 1
  pos : 0 < H
  range : Range S a H
  pd : 0 < δ
  low : δ ≤ η
  gap : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j →
    10000000000000000*J*S.d i ≤ η*(fraction δ*S.d j)

namespace Data
variable (p : Data S c ε η J H δ a t)
include p

theorem pf : 0 < fraction δ := div_pos p.pd (by norm_num)

theorem shrink : 200*fraction δ ≤ 1 := by
  unfold fraction
  linarith only [p.low,p.setup.hc]

theorem wide (m : i ∈ S.M) : 64000*H ≤ S.d i := by
  linarith only [(p.range _ m).1,mul_le_mul_of_nonneg_right (p.small _ m)
    (S.positive_d _ m).le,mul_le_mul_of_nonneg_right p.setup.tiny (S.positive_d _ m).le]

theorem le (m : i ∈ S.M) : H ≤ S.d i := by linarith only [p.wide m,p.pos]

theorem width (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i) :
    ‖(S.L x).residual (S.Q i y)‖ ≤ 2*H :=
  ((p.band _ m).2 _ h _ l).trans (p.range _ m).2

theorem short (m : i ∈ S.M) (l : j ∈ S.M) (g : 2*S.d i ≤ S.d j) :
    S.d i ≤ η/100000*(fraction δ*S.d j) := by
  linarith only [p.gap _ m _ l g,mul_le_mul_of_nonneg_right p.setup.high
    (S.positive_d _ m).le,S.positive_d _ m]

theorem tiny (m : i ∈ S.M) (l : j ∈ S.M) (g : 2*S.d i ≤ S.d j) :
    1000000*S.d i ≤ fraction δ*S.d j := by
  linarith only [p.gap _ m _ l g,mul_le_mul_of_nonneg_right p.setup.high
    (S.positive_d _ m).le,S.positive_d _ m,mul_le_mul_of_nonneg_right p.setup.hc
      (mul_pos p.pf (S.positive_d _ l)).le]

theorem bill (m : i ∈ S.M) :
    H/(fraction δ*S.d i)*(δ/2*S.d i) = 500000*H := by
  have d := S.positive_d _ m
  have l := p.pd
  unfold fraction
  field_simp
  ring

theorem steps : PathData S 2 δ (fun i => H/(fraction δ*S.d i)) (travel H δ ∘ S.d) := by
  refine ⟨⟨p.pd,fun _ m => div_pos p.pos (mul_pos p.pf (S.positive_d _ m)),?_,?_,?_⟩,?_⟩
  · intro i m
    have d := S.positive_d _ m
    have h := p.pos
    have f := p.pf
    simp only [Function.comp_apply,travel]
    field_simp
  · intro i j m l g
    rw [div_le_iff₀ (mul_pos p.pf (S.positive_d _ l)),one_mul]
    linarith only [p.tiny m l g,p.le m,p.pos]
  · intro i j m l g
    have z := p.tiny m l g
    unfold fraction at z
    linarith only [z,S.positive_d _ m]
  intro i j m l _ g x y C₀ f hx hy
  refine Span.project f ?_ ?_
  · have z := p.tiny m l g
    unfold fraction at z
    linarith only [Aspect.span m hx hy,z,S.positive_d _ m]
  refine (p.toMeasurements.across m hx hy).trans ?_
  linarith only [p.bill l,(p.range _ m).2,p.pos]

end Data

end
end Voronoi.FixedWidth
