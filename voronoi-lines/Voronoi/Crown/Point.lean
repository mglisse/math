import Voronoi.Crown.Spatial

/-!
# A counting rule for a common point attached to each mark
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

def Placed (E : Type) [MetricSpace E] (x : ℕ → ℕ) (J : ℝ) (g : ℕ → ℕ) (S : Sample R3 χ) :=
  Overlay.Realizes S.M (Guard.band S) E (x (levels S.n)) J (g (levels S.n))

theorem placed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (j : 1 ≤ J) (m₀ : Rate μ 1 x₀) (c : Rate μ 2 g) :
    Guard.Bound (χ:=χ) (Placed E x₀ J g) (Rate μ 2) :=
  spatial χ E j m₀ c

theorem point (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Q : Sample R3 χ → Prop} (j : 1 ≤ J) (m₀ : Rate μ 1 x₀) (c : Rate μ 2 g)
    (w : ∀ S, Q S → Placed E x₀ J g S) :
    Guard.Bound Q (Rate μ 2) := by
  obtain ⟨f,t,h⟩ := placed (χ:=χ) E j m₀ c
  exact ⟨f,t,fun S z => h S (w S z)⟩

end
end Voronoi.Crown
