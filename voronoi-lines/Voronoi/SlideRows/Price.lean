import Voronoi.SlideRows.Tests

/-!
# A single exponential for the sliding test
-/

namespace Voronoi.SlideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {u₀ : Z → Fin n} {u₁ : Fin b → Z → Fin n}
variable {Y : Z → R3} {T : Table S Z b} {r₁ : Fin b → Z → ℝ}

theorem price {f : ℕ → ℕ} (a : Rate .height 0 f) (D : ℕ) :
    Rate .height 0 (fun h => slots D (f h)) :=
  ((a.add (.const 1)).mul (.const _)).add (.const 1)

theorem paid (d : ℕ) : Needle.Uniform (Paid d) (Rate .height 1) := by
  obtain ⟨ε,pos,g⟩ := RadialMoves.estimate
  obtain ⟨G,D,cfg,pack⟩ := setup pos
  obtain ⟨x,y,u,v,test⟩ := g d 1
  refine ⟨_,RunLists.price (price u D) v 0,?_⟩
  intro h N low
  exact ⟨slots D (x h),y h,⟨many ..,low⟩,fun ord a => graph ord a cfg pack (test h)⟩

end
end Voronoi.SlideRows
