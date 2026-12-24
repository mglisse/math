import Voronoi.Turning.All
import Voronoi.Chords.Count

/-!
# Grouped marks with copies of line labels
-/

namespace Voronoi.Assignments

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Copies Bundle Chords
variable {τ κ : ℝ} {β : Type}

theorem grouped (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (len : Rate μ 0 x) (sf : Rate μ (Current.extra μ+1) f) :
    Guard.Bound (χ:=χ) (fun S =>
      Assigned (x (levels S.n)) R f S ∧ ∃ x g, Places S id S.d x g) (Rate μ 2) := by
  let K := 4000*max 1 R+1
  have large : 4000*max 1 R < K := lt_add_one _
  have pk : 0 < K := by unfold K; positivity
  obtain ⟨D,s⟩ := Spatial.packing (R3 × ℝ) (8*K+2)
  obtain ⟨B,h,pr,pos,leaf⟩ := Span.diameter pv pz
  have b := Rates.rows pv.need len
  have pl := ((pv.price (fun h => (V h).need)).density.add sf).mul ((Rate.const 2).mul (Current.letters b 2))
  have g := Span.layer_cost (Rates.space (.const D) b) pr (pl.lift (by cases μ <;> decide))
  refine ⟨_,(Rate.const B).mul (Costs.fee (B:=Rate μ 2) g),?_⟩
  rintro S ⟨⟨β,u,v,p,z,l,h,t⟩,x,y,a⟩
  refine h.spatial (S.size.trans (levels_large _).le) pk s
    (fun _ m A => t.price (V (levels S.n)) large (Nat.lt_succ_self _) a m A) (pos _) ?_ S.s.size S.small
  intro i hi
  simpa only [pow_zero,mul_one] using leaf _ (S.piece (reprPt id S.d x y) i) rfl (a.leaf hi).1

end
end Voronoi.Assignments
