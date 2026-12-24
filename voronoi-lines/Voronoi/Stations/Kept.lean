import Voronoi.Stations.Tasks
import Voronoi.Falling.Ordinary

/-!
# The comparison supplied by the assigned root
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
variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}

/-- The properties of an assignment used by the order argument.
The root is allowed to be outside the set of marks being counted. -/
structure Kept (S : Sample R3 χ) (c ε η J δ : ℝ) (a t g : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) : Prop
    extends Falling.Ordinary S c ε η J δ a t g where
  inside : I ⊆ S.M
  mem : ∀ {i}, i ∈ I → root i ∈ S.M
  smaller : ∀ {i}, i ∈ I → i ≠ root i → g i < g (root i)
  follows : ∀ {i x}, i ∈ I → x ∈ i → ∃ z, Link S i (root i) x z
  apart : ∀ {i j x}, i ∈ I → j ∈ I → g (root i) < g (root j) →
    Guard.band S i = Guard.band S j → x ∈ i → x ∈ j →
    J*S.d (root i) ≤ ‖S.Q i x-S.Q j x‖ ∨
    J*(t (root i)/2) ≤ S.r i*‖normal S i x-normal S j x‖

namespace Kept
variable (d₀ : Kept S c ε η J δ a t g I root)
include d₀

theorem large : 1000000000000 ≤ J := by
  have h : c ≤ 1/100000000 := by linarith only [d₀.choice,d₀.setup.pos]
  have z := mul_le_mul h h d₀.setup.pos.le (by norm_num)
  linarith only [d₀.setup.band,mul_le_mul_of_nonneg_right z d₀.setup.jp.le]

theorem short (mi : i ∈ I) (ne : i ≠ root i) :
    10000000000000000*S.d i ≤ δ*S.d (root i) := by
  have u := d₀.inside mi
  exact (mul_le_mul_of_nonneg_left (d₀.toOrdinary.le u)
    (by norm_num : (0:ℝ) ≤ 10000000000000000)).trans
    (d₀.gap u (d₀.mem mi) (d₀.smaller mi ne))

theorem below_diam (mi : i ∈ I) : S.d i ≤ S.d (root i) := by
  by_cases e : i = root i
  · exact (congrArg S.d e).le
  linarith only [d₀.short mi e,S.positive_d _ (d₀.inside mi),
    mul_le_mul_of_nonneg_right (d₀.low.trans d₀.setup.hc) (S.positive_d _ (d₀.mem mi)).le]

theorem thin_mark (mi : i ∈ I) (ne : i ≠ root i) :
    1000000000*S.d i ≤ S.d (root i) := by
  linarith only [d₀.short mi ne,S.positive_d _ (d₀.inside mi),
    mul_le_mul_of_nonneg_right (d₀.low.trans d₀.setup.hc) (S.positive_d _ (d₀.mem mi)).le]

end Kept

end
end Voronoi.Stations
