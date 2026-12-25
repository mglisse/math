import Voronoi.LongCore.Test

/-!
# One exponential per supporting pair in a single radius band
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

open Budget

theorem per_pair (d : ℕ) :
    ∃ C : ℕ, ∀ h (S : Sample R3 (some d)), S.n ≤ 2^h → Fintype.card (Time S) ≤ 2^h →
      band S → S.M.card ≤ (support S.M).card * 2^((logStar h+2)^C) :=
  ShortCore.reduction (test d)

theorem marks (d : ℕ) :
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ S : Sample R3 (some d), band S →
      S.M.card ≤ (support S.M).card * f (levels S.n) :=
  ShortCore.marks (test d)

end
end Voronoi.LongCore
