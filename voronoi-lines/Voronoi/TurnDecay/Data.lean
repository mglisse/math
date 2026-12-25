import Voronoi.TurnDecay.Ball

/-!
# Distances controlled in units of the earlier observation
-/

namespace Voronoi.TurnDecay

open Finset Exponent
open scoped Classical
noncomputable section

variable {n m b L : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {i j k l : Fin n} {a : Bool} {K G M A B R ε δ : ℝ}
variable {P : Fin n → Z → R3} {w : Fin n → Z → ℝ} {t : Fin b ↪o Fin n}

/-- Along a star every later point lies in an annulus about
the earlier point, whose radius depends only on the latter. -/
structure Data (V : Bool → Z → β) (E : Finset Z) (P : Fin n → Z → R3)
    (w : Fin n → Z → ℝ) (K : ℝ) : Prop where
  large : 1 ≤ K
  pos : ∀ e ∈ E, ∀ i, 0 < w i e
  lower : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → w i e ≤ K*‖P i e-P j z‖
  upper : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → ‖P i e-P j z‖ ≤ K*w i e

namespace Data
variable (p : Data V E P w K)
include p

theorem positive : 0 < K := zero_lt_one.trans_le p.large

theorem pick (u : F ⊆ E) (t : Fin b ↪o Fin n) : Data V F (P ∘ t) (w ∘ t) K :=
  ⟨p.large,fun _ l i => p.pos _ (u l) (t i),fun _ _ l _ m eq _ _ lt =>
    p.lower _ _ (u l) _ (u m) eq _ _ (t.strictMono lt),fun _ _ l _ m eq _ _ lt =>
    p.upper _ _ (u l) _ (u m) eq _ _ (t.strictMono lt)⟩

theorem nearby (m : e ∈ E) (le : i ≤ j) : ‖P j e-P i e‖ ≤ K*w i e := by
  rcases le.eq_or_lt with rfl|u
  · rw [sub_self,norm_zero]
    exact (mul_pos p.positive (p.pos _ m _)).le
  rw [norm_sub_rev]
  exact p.upper false _ m _ m rfl _ _ u

end Data

end
end Voronoi.TurnDecay
