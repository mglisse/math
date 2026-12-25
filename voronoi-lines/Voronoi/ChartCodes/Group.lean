import Voronoi.ChartCodes.Chart

/-!
# A group of close contact data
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

theorem grouped (q : Ready T V E L K η)
    (test : SixEdges.Test R3 0 j₀ (10000+1) (2000*δ)) (many : Exposure.charge 0 j₀ d < b)
    (z : Setup K η δ) (w : 0 < n) (l : ThinCodes.band E T.D c) (r₀ : 0 < c)
    (ne : E.Nonempty) (h : Tight T E (δ*c))
    (p : Fine u δ) (count : Fintype.card (Fin g)*b < n) (c₀ : Colors T E r s) :
    ThinAt V E (LocalTilt.price n (Fintype.card (Fin g)) 2) := by
  obtain ⟨B,rfl,v⟩ := chart q z.good (by linarith only [z.small]) w l r₀ z.cap ne h
  exact in_chart q test many z v h p count c₀

end
end Voronoi.ChartCodes
