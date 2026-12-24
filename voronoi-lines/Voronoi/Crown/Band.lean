import Voronoi.Crown.Exact
import Voronoi.Recursive.Paired

/-!
# Counting marks whose radii lie within a factor two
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

theorem marks (χ : Option ℕ) :
    ∃ f : ℕ → ℕ, Rate μ 2 f ∧ ∀ S : Sample R3 χ, band S →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨D,a⟩ := Spatial.packing (Data × ℝ) (8*3+2)
  obtain ⟨b,K,f,g,o,t,p,w⟩ := tests (μ:=μ) χ (D*2)
  obtain ⟨m,c⟩ := Spatial.packing (Data × ℝ) (8*(3*(16*K))+2)
  refine ⟨_,clique_three D (required (.const m) t.rise) p,?_⟩
  intro S u
  have geo : Geometric (position S) (pairs S) (D*2) (b (levels S.n)) (f (levels S.n)) (16*K) := by
    intro H h A v
    obtain ⟨P,d⟩ := make_lists o u A h v
    exact w d
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact Recursive.paired_of_unique (Towers.logStar (3*levels S.n))
    (by norm_num) a (by linarith only [o]) c (unique S u)
    (comparable u) (g _) geo rank card (supported S) (small S) S.small S.M (fun _ m => full m)

end
end Voronoi.Crown
