import Voronoi.LongCore.Graph

/-!
# Closing the one-band graph test
-/

namespace Voronoi.LongCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression WideStars Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

theorem test (d : ℕ) : ShortCore.Test d := by
  obtain ⟨b,k,J,_,t⟩ := LongCore.graph d
  intro L
  refine ⟨⟨fun _ => b,fun _ => k,fun _ => (L+1)^2 * J,
    .const _,.const _,.const _,?_⟩⟩
  intro h S Z β _ V E T _ q p
  exact t le_rfl q p

end
end Voronoi.LongCore
