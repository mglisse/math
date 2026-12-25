import Voronoi.PowerBand.Reduce

/-!
# Projection to a single square range
-/

namespace Voronoi.PowerBand

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem square_test : Guard.Bound (χ:=χ) (Subsets.Valid Powers.test) (Rate .height 1) := by
  obtain ⟨u,s,r⟩ := SquareBand.samples χ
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
end Voronoi.PowerBand
