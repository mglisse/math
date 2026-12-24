import Voronoi.Travel.Local
import Voronoi.Tandem.Spatial
import Voronoi.Rates.Tickets

/-!
# Travel in the same or opposite directions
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

open Tier Synchrony

def required (V : Motion χ) (N : ℕ) := amount N V.need + V.need + 1

theorem required_cost (a : Current.Profile μ V) (N : ℕ) :
    Rate μ 1 (fun h => required (V h) N) :=
  ((Rates.down (.const N) a.need).add a.need.rise).add (.const 1)

theorem move (V : Motion χ) (pack : Spatial.Packing ℝ 10000 n) :
    ∀ q (S : Sample R3 χ) (F : S.label → S.label → Prop) U signs,
      Steps S F (required V n) U signs → Sparse univ F q (V.price V.need (levels S.n)) := by
  unfold required
  intro q S F U signs p
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty (fun x y f => ne ⟨x,y,f⟩)
  obtain ⟨x,y,a⟩ := ne
  let e : Edges F := ⟨(x,y),a⟩
  by_cases opp : signs true = signs false
  · exact p.together V q e pack (by omega) opp
  exact p.opposite opp V q e (by omega)

end
end Voronoi.Road
