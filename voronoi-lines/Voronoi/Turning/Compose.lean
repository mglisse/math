import Voronoi.Turning.Cost

/-!
# Using the first order to separate the radius bands
-/

namespace Voronoi.Turning

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Endpoint Timeline ContactOrder Banded Banded.Plan.Trial
variable {L D : ℕ}

theorem compose (χ : Option ℕ) (s : Rate μ 1 x) (a : Rate μ 2 f) :
    ∃ l : ℕ → ℕ, Rate μ 2 l ∧
    ∀ {S : Sample R3 χ} (p : Plan S),
      Limit univ (contract p.group (occurrences S.M)) (x (levels S.n)) (f (levels S.n)) →
      S.M.card ≤ (support S.M).card * l (levels S.n) := by
  obtain ⟨D,u⟩ := Spatial.packing ((ℝ × Data) × ℝ) (8*3+2)
  obtain ⟨n,w⟩ := Spatial.packing ℝ (2+1)
  obtain ⟨b,K,g,_,o,y,z,v⟩ := Crown.tests (μ:=μ) χ (D*2)
  obtain ⟨k,c⟩ := Spatial.packing ((ℝ × Data) × ℝ) (8*(3*(16*K))+2)
  have count := (y.rise.add (.const 1)).add (extra_cost s)
  refine ⟨_,clique_three D (required (.const k) count) (cost_bound (D*2) n s a z),?_⟩
  intro S p t
  let m := x (levels S.n)
  obtain ⟨R,r⟩ := p.unit_exists
  have geo : Geometric (p.place R) (pairs S) (D*2) (b (levels S.n)+1+extra m)
      (cost (D*2) (f (levels S.n)) (g (levels S.n)) n m) (16*K) := by
    intro H h A y
    obtain ⟨B,_⟩ := p.trials A y
    exact B.divide o r h w t (fun {i} _ _ d => v (S:=p.block i) d)
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact Recursive.paired_of_unique (Towers.logStar (3*levels S.n)) (by norm_num) u (by linarith only [o]) c (p.inj r)
    (p.comp r) (by omega) geo rank card (supported S) (small S) S.small S.M (fun _ m => full m)

end
end Voronoi.Turning
