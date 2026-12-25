import Voronoi.ChartCodes.Band

/-!
# Combining all bands of comparable chords
-/

namespace Voronoi.ChartCodes

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies WalkBands Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}
variable {M₀ : ℝ} {D g C : ℕ} {u : R3 → Fin g}

theorem comparable (q : Ready T V E L K η)
    (test : SixEdges.Test R3 0 j₀ (10000+1) (2000*δ)) (many : Exposure.charge 0 j₀ d < b)
    (z : Setup K η δ) (pk : Spatial.Packing Full (40/δ+1) D)
    (p : Fine u δ) (count : Fintype.card (Fin g)*b < n) (c₀ : Colors T E r s)
    (same : ThinCodes.ratio V E T.D M₀) (h : M₀ ≤ 2^k) :
    ThinAt V E (LocalTilt.price n (Fintype.card (Fin g)) 2*(D*2)*(k+1)) := by
  refine ThinCodes.bands same (fun _ m => q.chord m) h ?_
  intro F sub _ c r₀ l
  exact in_band (q.sub sub) test many z l r₀ pk p count (fun _ m => c₀ _ (sub m))

end
end Voronoi.ChartCodes
