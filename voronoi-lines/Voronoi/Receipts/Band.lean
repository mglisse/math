import Voronoi.Receipts.Subsets

/-!
# One band of radii on the selected roles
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

theorem valid : Guard.Bound (χ:=χ) (Subsets.Valid in_band) (Rate μ 2) := by
  obtain ⟨f,s,r⟩ := Crown.marks (μ:=μ) χ
  refine ⟨f,s,?_⟩
  rintro S ⟨c,h⟩
  have p : 0 < (2:ℝ)^c := by positivity
  have b : ContactOrder.band (S.scaled p) := by
    intro i m
    obtain ⟨x,l⟩ := card_pos.mp (by rw [S.s.size i m]; omega)
    have z := h i m x l
    rw [(S.s.mark i m).radius x l] at z
    rw [S.scaled_r]
    exact ⟨(one_le_div p).mpr z.1,(div_le_iff₀ p).mpr z.2⟩
  exact r (S.scaled p) b

end
end Voronoi.Receipts
