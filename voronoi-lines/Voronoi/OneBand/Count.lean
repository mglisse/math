import Voronoi.OneBand.Prices
import Voronoi.Recursive

/-!
# Counting marks in one band using the iterated repetition estimate
-/

namespace Voronoi.OneBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder
open scoped Classical
noncomputable section

open Endpoint Timeline
variable {χ : Option ℕ} {J b k n q m d L : ℕ}
variable {S : Sample R3 χ} {f : ℕ → ℕ}

theorem marks (χ : Option ℕ) (J : ℕ) :
    ∃ f : ℕ → ℕ, Agreement.Bound J f ∧ ∀ S : Sample R3 χ, band S →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨D,a⟩ := Spatial.packing (Data × ℝ) (8*3+2)
  obtain ⟨b,K,f,g,o,p,w⟩ := tests χ J (D*2)
  obtain ⟨m,c⟩ := Spatial.packing (Data × ℝ) (8*(3*(16*K))+2)
  refine ⟨_,Recursive.cost D (Grid.required m b) p,?_⟩
  intro S u
  have geo : Geometric (position S) (pairs S) (D*2) b (f (levels S.n)) (16*K) := by
    intro H h A v
    obtain ⟨P,d⟩ := make_lists o u A h v
    exact w d
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact Recursive.paired_of_unique J (by norm_num) a (by linarith only [o]) c (unique S u)
    (comparable u) g geo rank card (supported S) (small S) S.small S.M (fun _ m => full m)


theorem levels_bound : Agreement.Bound 1 levels := (Agreement.Bound.var.pow 4).log

theorem at_levels (a : Agreement.Bound J f) : Agreement.Bound (J+1) (fun n => f (levels n)) := by
  rw [Nat.add_comm]
  exact a.comp levels_bound

theorem tested (χ : Option ℕ) (J : ℕ) :
    ∃ C : ℕ, ∀ S : Sample R3 χ, band S →
      S.M.card ≤ (support S.M).card * (C * (Agreement.steps J S.n + 1)) := by
  obtain ⟨f,s,g⟩ := marks χ J
  obtain ⟨C,c⟩ := Recursive.linear_bound (at_levels s)
  exact ⟨C,fun S t => (g S t).trans (Nat.mul_le_mul_left _ (c _))⟩

end
end Voronoi.OneBand
