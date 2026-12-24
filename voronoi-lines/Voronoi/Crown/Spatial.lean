import Voronoi.Crown.Band
import Voronoi.Mount.Count

/-!
# The uniform mark bound from one common spatial coordinate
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

theorem spatial (χ : Option ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (j : 1 ≤ J) (m₀ : Rate μ 1 x₀) (c : Rate μ 2 g) :
    ∃ f : ℕ → ℕ, Rate μ 2 f ∧ ∀ S : Sample R3 χ,
      Overlay.Realizes S.M (Guard.band S) E (x₀ (levels S.n)) J (g (levels S.n)) →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨D,a⟩ := Spatial.packing ((E × Data) × ℝ) (8*3+2)
  obtain ⟨b,K,f,_,o,t,p,w⟩ := tests (μ:=μ) χ (D*2)
  obtain ⟨k,q⟩ := Spatial.packing ((E × Data) × ℝ) (8*(3*(16*max K J))+2)
  obtain ⟨n,d⟩ := Spatial.packing E (2+1)
  have length₀ := required (.const k) ((t.rise.add (.const 1)).add m₀)
  have price₀ := (p.mul (.const (2*1))).maximum (((Rate.const (D*2)).mul c).mul (.const (2*(n*2))))
  refine ⟨_,clique_three D length₀ price₀,?_⟩
  intro S y
  refine Mount.count (Towers.logStar (3*levels S.n)) o j d a q y ?_
  intro Y H P eq
  revert P
  rw [←eq]
  exact fun v => w v

end
end Voronoi.Crown
