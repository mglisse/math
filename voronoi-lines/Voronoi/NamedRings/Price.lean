import Voronoi.NamedRings.Total

/-!
# The price at the sample height for a quadratic set of names
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}
variable [LinearOrder κ] [Fintype κ]

open Tier Towers Budget

theorem price (d : ℕ) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] :
    ∃ L : ℕ, ∀ {x y : ℕ → ℕ} {G : ℝ}, 1 ≤ G → Rate .height 0 x → Rate .height 1 y →
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ S : Sample R3 (some d),
      ∀ {κ : Type} [LinearOrder κ] [Fintype κ] {π₀ : κ → S.label} {name : S.label → S.label → κ}
        {w : Finset S.label → Finset κ}, Copies.Names S.M π₀ name w → Fintype.card κ ≤ S.n^2 →
        NamedKeys.Places name S.M (Guard.band S) Y (levels S.n) L (x (levels S.n)) (y (levels S.n)) G →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨L,u⟩ := NamedRings.per_pair d Y
  refine ⟨L,?_⟩
  intro x y G o b g
  obtain ⟨C,c⟩ := u o b g
  refine ⟨_,(((Tier.height .height).add (.const 2)).pow C).exp 2,?_⟩
  intro S κ _ _ π₀ name w z rank s
  refine c _ S (by simpa only [card_univ] using S.rank_size)
    (by rw [Fintype.card_fin]; exact levels_large _) z ?_ s
  exact rank.trans ((Nat.pow_le_pow_right S.positive (by decide : 2 ≤ 4)).trans (levels_large _).le)

end
end Voronoi.NamedRings
