import Voronoi.Receipts.Band

/-!
# Counting the radii visible to subsets
-/

namespace Voronoi.Receipts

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
open TwoScales

theorem radius : ∃ f, Rate μ 2 f ∧ ∀ S : Sample R3 χ,
    Hulls.Projects S (tagAt S) (f (levels S.n)) := by
  obtain ⟨v,p,t⟩ := bills (χ:=χ) (P:=in_band) stable (valid (μ:=μ))
  refine ⟨_,p.add (Rate.const 1),?_⟩
  intro S
  refine Subsets.projects t ?_
  intro i m T s _ x h
  change ‖(S.L x).residual (S.X i)‖ ∈ Set.Icc ((2:ℝ)^Dyadic.idx (S.r i)) _
  rw [(S.s.mark i m).radius x (s h)]
  exact Dyadic.band (S.positive_r i m) rfl

end
end Voronoi.Receipts
