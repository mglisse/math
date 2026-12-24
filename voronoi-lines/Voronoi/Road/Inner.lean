import Voronoi.Road.Annuli

/-!
# Position tests with a variable number of steps
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

open Tier

def Inner (P : Angles χ) (b : ℕ → ℕ) (g : ℕ → ℕ) (m : ℕ) :=
  ∀ (S : Sample R3 χ) T D U, Patch (P.atQ (levels S.n)) S T D U →
    Tandem.Draw R3 (b (levels S.n)) (gap P) (g (levels S.n)) m S

theorem inner (a : Current.Profile μ V) (t : Rate μ 0 P.labels) :
    ∃ (m : ℕ) (b g : ℕ → ℕ), Rate μ 1 b ∧ Rate μ 2 g ∧ Inner P b g m := by
  obtain ⟨l,f,u,v,d⟩ := trials a
  obtain ⟨B,h⟩ := Spatial.packing R3 4000
  exact ⟨B*2+1,_,_,rows_cost P u,cost_bound t u v,
    fun S _ _ _ p => draw P (d (levels S.n)) h p⟩

end
end Voronoi.Road
