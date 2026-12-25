import Voronoi.NodeRows.Test
import Voronoi.EscapeRows.Price

/-!
# Pinned returns with an assigned length for each pair
-/

namespace Voronoi.PathMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

/-- The assigned length can be smaller than the diameter of all contacts. -/
structure Pinned (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → S.label → S.label → ℝ) (Y : Z → R3) (G : ℝ) : Prop
    extends Seen T V E L where
  start : ∀ e ∈ E, ∀ i, 4*G*initial T w e ≤ assigned T w i e
  base : ∀ e ∈ E, dist (T.Q e false) (Y e) ≤ 3*initial T w e
  near : ∀ e ∈ E, ∀ i a, ‖contact T i e a-Y e‖ ≤ 7*assigned T w i e
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i, G*‖Y e-Y z‖ ≤ assigned T w i e
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → G*assigned T w i e ≤ assigned T w j z
  stays : ∀ e ∈ E, ∀ i, ∃ a, ∀ j, G*‖contact T i e a-Y e‖ ≤ assigned T w j e

theorem Pinned.sub (p : Pinned T V E L w Y G) (l : F ⊆ E) : Pinned T V F L w Y G :=
  ⟨p.toSeen.sub l,fun _ m => p.start _ (l m),fun _ m => p.base _ (l m),
    fun _ m => p.near _ (l m),fun _ _ m _ u => p.close _ _ (l m) _ (l u),
    fun _ _ m _ u => p.later _ _ (l m) _ (l u),fun _ m => p.stays _ (l m)⟩

def Test (S : Sample R3 (some d)) (name : S.label → S.label → γ)
    (w : Finset S.label → S.label → S.label → ℝ) (G : ℝ) (h L n J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Table S Z n}
    {Y : Z → R3}, LocalKeys.Size Z h → StarSelect.Synced name V E T.l →
      Pinned T V E L w Y G → ThinAt V E J

end
end Voronoi.PathMoves
