import Voronoi.WalkBands.Patch
import Voronoi.SmallStars.Projected

/-!
# Returning to the repeated vertex names
-/

namespace Voronoi.WalkBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies SmallStars
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}

theorem few (q : Ready T V F L K η) (w : Model T V F P f)
    (u : SixEdges.Ends (projectedPairs (F.image f))) :
    Few V F true (fun _ _ => True) (· ≠ ·) :=
  projected q.copies q.simple u (fun _ m => w.pair m)

end
end Voronoi.WalkBands
