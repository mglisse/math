import Voronoi.Banded.Divide
import Voronoi.OneBand.Costs
import Voronoi.ContactOrder.Codes

/-!
# Composition of a common order with the two-ended test
-/

namespace Voronoi.Banded

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {g : Finset S.label → ℕ} {scale : ℕ → ℝ}

open Plan.Trial Repetition

/-- Zero cost for the number of groups. It suffices to control the common
graph of disjoint ranges of groups and use one radius band per group. -/
theorem compose_at (J : ℕ) (χ : Option ℕ) (m : ℕ) {f : ℕ → ℕ} (a : Agreement.Bound J f) :
    ∃ l : ℕ → ℕ, Agreement.Bound J l ∧
    ∀ {S : Sample R3 χ} (p : Plan S),
      Limit univ (contract p.group (occurrences S.M)) m (f (levels S.n)) →
      S.M.card ≤ (support S.M).card * l (levels S.n) := by
  obtain ⟨D,u⟩ := Spatial.packing ((ℝ × Data) × ℝ) (8*3+2)
  obtain ⟨n,w⟩ := Spatial.packing ℝ (2+1)
  have test := OneBand.tests χ J
  obtain ⟨b,K,g,_,o,z,v⟩ := test (D*2)
  obtain ⟨k,c⟩ := Spatial.packing ((ℝ × Data) × ℝ) (8*(3*(16*K))+2)
  have price : Agreement.Bound J (fun t => cost (D*2) (f t) (g t) n m) :=
    (z.mul (.const _)).add ((((Agreement.Bound.const _).mul a).mul (.const _)).mul (.const _))
  refine ⟨_,Recursive.cost D (Grid.required k (b+1+extra m)) price,?_⟩
  intro S p t
  obtain ⟨R,r⟩ := p.unit_exists
  have geo : Geometric (p.place R) (pairs S) (D*2) (b+1+extra m)
      (cost (D*2) (f (levels S.n)) (g (levels S.n)) n m) (16*K) := by
    intro H h A y
    obtain ⟨B,_⟩ := p.trials A y
    exact B.divide o r h w t (fun {i} _ _ d => v (S:=p.block i) d)
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact Recursive.paired_of_unique J (by norm_num) u (by linarith only [o]) c (p.inj r)
    (p.comp r) (by omega) geo rank card (supported S) (small S) S.small S.M (fun _ m => full m)

theorem compose (χ : Option ℕ) (m : ℕ) {f : ℕ → ℕ} (a : Small f) :
    ∃ l : ℕ → ℕ, Small l ∧
    ∀ {S : Sample R3 χ} (p : Plan S),
      Limit univ (contract p.group (occurrences S.M)) m (f (levels S.n)) →
      S.M.card ≤ (support S.M).card * l (levels S.n) := by
  obtain ⟨l,h,v⟩ := compose_at 1 χ m a.iterated
  exact ⟨l,h.small,v⟩

end
end Voronoi.Banded
