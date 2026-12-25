import Voronoi.ShortCore.Test

/-!
# A conditional single exponential per pair in one radius band
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

open ContactOrder Budget

theorem reduction (q : Test d) :
    ∃ C : ℕ, ∀ h (S : Sample R3 (some d)), S.n ≤ 2^h → Fintype.card (Time S) ≤ 2^h →
      band S → S.M.card ≤ (support S.M).card * 2^((logStar h+2)^C) := by
  obtain ⟨η,G,v⟩ := plans
  obtain ⟨P⟩ := v d
  obtain ⟨D,a⟩ := Spatial.packing (Data × ℝ) (8*3+2)
  obtain ⟨m,c⟩ := Spatial.packing (Data × ℝ) (8*(3*(16*G))+2)
  obtain ⟨u⟩ := q (D*2)
  exact u.count P a c

theorem marks (q : Test d) :
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ S : Sample R3 (some d), band S →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨C,c⟩ := reduction q
  refine ⟨_,(((Tier.height .height).add (.const 2)).pow C).exp 2,?_⟩
  intro S s
  exact c _ S (by simpa only [card_univ] using S.rank_size)
    (by rw [Fintype.card_fin]; exact levels_large _) s

end
end Voronoi.ShortCore
