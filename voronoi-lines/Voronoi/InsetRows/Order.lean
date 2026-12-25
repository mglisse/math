import Voronoi.CompassRows.Price
import Voronoi.Inset.Pass
import Voronoi.FineLists.Short

/-!
# Recovering fine order on incident edges by keeping alternate rounds
-/

namespace Voronoi.InsetRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Batch Inset
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I : Finset (Finset S.label)} {K₀ L₀ : ℕ} {zone : Batch.Zone}
variable {κ : Type} {key : Finset S.label → κ}

theorem ordered {D : ℕ} {ι α β τ : Type} [LinearOrder τ] {U : Finset ι}
    {e : ι → α × α} {k : ι → β} {x y : ι → τ}
    (t : Between U x y e k)
    (a : RunLists.Test U y e (fun i j => k i = k j) h b D) :
    RunLists.Test U x e (fun i j => k i = k j) h (2*b) D := by
  intro Z γ _ V l E X size z
  apply a (X:=X ∘ Inset.even) (l:=l) size
  refine ⟨z.copies,fun _ => z.mem _,fun _ => z.label _,fun _ _ => z.same _ _,?_⟩
  intro u i j r w m v q eq
  have p := t.high (z.mem (Inset.even i) w m) (z.mem (Inset.odd i) w m)
    ((z.label _ _ m).trans (z.label _ _ m).symm) (z.same _ _ _ m)
    (z.ord u _ _ (Inset.order i) w m w m rfl)
  exact p.trans_lt ((z.ord u _ _ (Inset.skip r) w m v q eq).trans_le
    (t.low _ (z.mem _ _ q)))

end
end Voronoi.InsetRows
