import Voronoi.RampRows.Offer

/-!
# The first reduction for the remaining triples
-/

namespace Voronoi.RampRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label} {B : BranchRows.Selection n b k}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}

theorem Launch.stock (a : Launch p F h N) (s : Scene f) {w w' : s.Cell → ℕ}
    (eq : levels S.n = h) (tree : Branches.Tree s.Cell F) (ord : Branches.Walks w w') :
    ∃ I ⊆ S.M, S.M.card ≤ f.R.width S.M * Double.setup N + I.card ∧
      ∃ A, PairLists.Stock I f.R w s.coarse s.bottom A h (f.R.width S.M*N) N := by
  obtain ⟨b,D,c,v⟩ := a.2
  have y := a.1 s eq tree ord
  have z : S.M.card ≤ 2^h := eq ▸ Needle.size S
  exact PairLists.obtain_stock tree ord f.roles.valid z (fun _ m => (s.chain m).2.2.2.2.1)
    (fun _ m => (s.chain m).2.2.2.1.trans ((Climb.high s).low _ m))
    y.wide c (fun e => PairLists.Repeated.lower (v s ord.left e) (fun _ m => (s.chain m).1))

end
end Voronoi.RampRows
