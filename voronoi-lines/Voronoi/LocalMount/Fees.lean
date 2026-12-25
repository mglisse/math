import Voronoi.LocalMount.Bound

/-!
# The single exponential price at the sample height
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

open Tier Towers Budget
variable {f g x y : ℕ → ℕ}

theorem price (d : ℕ) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] :
    ∃ L : ℕ, ∀ {x y : ℕ → ℕ} {G : ℝ}, 1 ≤ G → Rate .height 0 x → Rate .height 1 y →
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ S : Sample R3 (some d),
      Realizes S.M (Guard.band S) Y (levels S.n) L (x (levels S.n)) (y (levels S.n)) G →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨L,u⟩ := per_pair d Y
  refine ⟨L,?_⟩
  intro x y G o b g
  obtain ⟨C,c⟩ := u o b g
  refine ⟨_,(((Tier.height .height).add (.const 2)).pow C).exp 2,?_⟩
  intro S s
  exact c _ S (by simpa only [card_univ] using S.rank_size)
    (by rw [Fintype.card_fin]; exact levels_large _) s

end
end Voronoi.LocalMount
