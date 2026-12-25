import Voronoi.EscapeRows.Free

/-!
# Comparing an earlier contact with the next anchor
-/

namespace Voronoi.EscapeRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

theorem reaches (p : Series T V E L w Y K) (m : e ∈ E) (i : Fin n) (a : Bool) :
    ‖contact T i e a-Y e‖ ≤ 201*w (T.X i e) := by
  refine p.near _ m _ (T.label e a) ?_
  cases a
  · exact (p.outer _ m i).left
  exact (p.outer _ m i).right

theorem size (p : Series T V E L w Y K) (pk : 1 ≤ K)
    (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i : Fin n) (o : Bool) :
    ‖contact T i e o-Y z‖ + S.d (T.X i e) ≤ 203*w (T.X i e) := by
  have t := (le_mul_of_one_le_left (norm_nonneg _) pk).trans (p.close _ _ m _ u eq i)
  linarith only [norm_sub_le_norm_sub_add_norm_sub (contact T i e o) (Y e) (Y z),t,
    reaches p m i o,p.high _ (p.outer _ m i).mem]

theorem positive (p : Series T V E L w Y K) (pg : 0 < G)
    (f : Free T w Y G s E s₀) (me : e ∈ E) (i : Fin m) (a) :
    0 < RadialMoves.step (row T s s₀) Y i e a := by
  obtain ⟨j,t⟩ := f i _ me a
  exact pos_of_mul_pos_right ((p.pos me _).trans t) pg.le

end
end Voronoi.EscapeRows
