import Voronoi.Width.Marks
import Voronoi.Short.Marks

/-!
# Counting by pairs in one band of contact diameters
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

/-- The witness may be chosen anywhere on the feature. -/
def InBand (L : α → Site R3) (k : ℕ) (D : ℝ) (i : Finset α) :=
  i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ d ∈ Set.Icc D (2*D)

theorem pairs (V : Motion) (P : Angles) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ (D : ℝ), 0 < D → ∀ A : Finset (Finset α), (∀ i ∈ A, InBand L k D i) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^ε := by
  obtain ⟨C,c,t⟩ := (band_count V P).support_bound pos
  refine ⟨C,c,?_⟩
  intro α _ _ n L sk k pk cap D pd A g
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap (Q:=fun _ _ d => d ∈ Set.Icc D (2*D)) g
  exact t n sk pk cap A ⟨U,sub,many,s,D,pd,w⟩

end
end Voronoi.Width
