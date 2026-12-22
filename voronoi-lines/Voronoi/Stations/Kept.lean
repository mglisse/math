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

structure Kept (S : Sample R3 χ) (c ε η J δ : ℝ) (a t g : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop
    extends Falling.Ordinary S c ε η J δ a t g, Plateaus.Selection S η δ S.d g I root n

theorem reach (h : Reach (Plateaus.Step S δ S.d g) k n i) :
    Reach (Paths.Link S 2 δ S.d) k n i := by
  induction h with
  | start => exact .start _
  | step _ e ih => exact .step ih e.toLink

namespace Kept
variable (d₀ : Kept S c ε η J δ a t g I root n)
include d₀

theorem large : 1000000000000 ≤ J := by
  have h : c ≤ 1/100000000 := by linarith only [d₀.choice,d₀.setup.pos]
  have z := mul_le_mul h h d₀.setup.pos.le (by norm_num)
  linarith only [d₀.setup.band,mul_le_mul_of_nonneg_right z d₀.setup.jp.le]

theorem cost_bound : 100000000*(n*δ) ≤ 1 := by
  linarith only [d₀.cost,d₀.setup.eh,d₀.setup.ec,d₀.choice,d₀.setup.pos]

theorem follows (mi : i ∈ I) (mx : x ∈ i) : ∃ z, Link S i (root i) x z := by
  obtain ⟨mk,r⟩ := d₀.path _ mi
  obtain ⟨z,h,C,l,m,_⟩ := d₀.toOrdinary.steps.follow mk (reach r) mx
  have v := d₀.inside mi
  have u := d₀.equal mi
  have b := d₀.cost_bound
  have d := S.positive_d _ mk
  have y := mul_le_mul_of_nonneg_right b d.le
  refine ⟨z,v,mk,mx,h,within_band mk v u.symm,within_band v mk u,?_,?_⟩
  · have a₀ : ‖S.Q i x-S.Q (root i) z‖ ≤ n*δ*S.d (root i) := (l.span _ m).near
    rw [norm_sub_rev]
    linarith only [y,a₀]
  have a₀ : 32*1*S.r (root i)*‖normal S i x-normal S (root i) z‖ ≤ n*δ*S.d (root i) :=
    l.normal (i,x) m
  rw [norm_sub_rev]
  linarith only [y,a₀,d]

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
