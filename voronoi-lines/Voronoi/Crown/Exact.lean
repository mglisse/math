import Voronoi.Crown.Catalog

/-!
# Exact samples and samples with recorded ties
-/

namespace Voronoi.Crown

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {d₀ : ℕ} {f g x₀ y₀ : ℕ → ℕ} {V : ℕ → Short.Motion χ} {Z : Short.Angles χ}

theorem tests (χ : Option ℕ) : Tests μ χ := by
  cases χ with
  | some d => exact weak_tests (μ:=μ) d
  | none =>
    intro L
    obtain ⟨b,K,f,p,g,s,l,w⟩ := weak_tests (μ:=μ) 0 L
    refine ⟨b,K,f,p,g,s,l,?_⟩
    intro S H P v
    apply w (P:=asRecord P)
    exact ⟨v.band,v.copies,fun _ m => ⟨(v.core _ m).mem,(v.core _ m).left,
        (v.core _ m).right,(v.core _ m).ne⟩,
      fun _ m k => ⟨(v.outer _ m k).mem,(v.outer _ m k).left,(v.outer _ m k).right,
        (v.outer _ m k).ne⟩,v.adjacent,v.length⟩

end
end Voronoi.Crown
