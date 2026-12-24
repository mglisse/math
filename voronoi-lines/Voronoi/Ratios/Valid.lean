import Voronoi.Ratios.Square
import Voronoi.Powers.Test

/-!
# Charging the resulting subset predicate
-/

namespace Voronoi.Ratios

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}

open Precision Powers

theorem valid : Guard.Bound (χ:=χ) (Subsets.Valid test) (Tier.Rate .height 2) := by
  obtain ⟨u,s,r⟩ := square (χ:=χ)
  refine ⟨u,s,?_⟩
  rintro S ⟨n,f⟩
  change ∀ i ∈ S.M, ∃ h : ℝ, Width S.L i (S.X i) h ∧ 0 < h ∧
    (∃ x ∈ i, ∃ y ∈ i, lower n*h ≤ dist (S.Q i x) (S.Q i y)) ∧
     ∀ x ∈ i, ∀ y ∈ i, dist (S.Q i x) (S.Q i y) ≤ ceiling n*h at f
  choose! h w p l b using f
  refine r S ⟨S.d,h,fun _ m => ⟨rfl,w _ m⟩,lower n,(Powers.compare n).1,?_⟩
  intro i mi
  obtain ⟨x,hx,y,hy,d⟩ := l _ mi
  obtain ⟨z,v,g,e⟩ := Bundle.achieved mi
  have above := e.ge.trans (b _ mi _ g.left _ g.right)
  have below := d.trans ((S.s.mark _ mi).spread x hx y hy)
  have big := above.trans (mul_le_mul_of_nonneg_right (Powers.compare n).2 (p _ mi).le)
  exact ⟨(le_div_iff₀ (p _ mi)).mpr (by
    linarith only [mul_le_mul_of_nonneg_right below (S.positive_d _ mi).le]),
    (div_le_iff₀ (p _ mi)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right big (S.positive_d _ mi).le])⟩

end
end Voronoi.Ratios
