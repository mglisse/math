import Voronoi.ChartCodes.Ratio

/-!
# A uniform comparable-length test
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

/-- The gap and the number of steps can be fixed before the
comparison factor at a vertex. -/
def Comparable (d : ℕ) :=
  ∃ (m : ℕ) (R σ : ℝ), 0 < m ∧ 1 ≤ R ∧ 0 < σ ∧ ∀ M : ℝ, ∃ J : ℕ,
    ∀ {S : Sample R3 (some d)} {Z β : Type} {n L : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z} {K η : ℝ} {r s : Fin (S.k+2)},
      m ≤ n → R ≤ K → 0 < η → η ≤ σ → Ready T V E L K η →
      Colors T E r s → ThinCodes.ratio V E T.D M → ThinAt V E J

theorem setup (test : SixEdges.Test R3 0 j₀ (10000+1) (2000*δ))
    (l : 96000/(1000*δ)^2 ≤ K) (p : 0 < η) (s : η ≤ δ/8000) :
    Setup K η δ := by
  have x : 0 < δ := by linarith only [test.pos]
  refine ⟨p,by linarith only [s,test.small],by linarith only [test.small,x],
    by linarith only [s],?_⟩
  linarith only [(div_le_iff₀ (by positivity)).mp l]

end
end Voronoi.ChartCodes
