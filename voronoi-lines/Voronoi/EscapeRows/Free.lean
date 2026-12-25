import Voronoi.EscapeRows.Windows

/-!
# Escape can occur at a different observation on each pair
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

def close (T : Table S Z n) (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ)
    (s : Fin m → (Fin b ↪o Fin n)) (e : Z) (i : Fin m) :=
  ∀ j, ∃ a : Bool, Stays (T.pick (s i)) w Y G e j a

def Free (T : Table S Z n) (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ)
    (s : Fin m → (Fin b ↪o Fin n)) (E : Finset Z) (s₀ : Fin m → Z → Fin b) :=
  ∀ i, ∀ e ∈ E, ∀ a, ∃ j, w (T.X (s i j) e) < G*RadialMoves.step T Y (s i (s₀ i e)) e a

theorem free (pb : 0 < b) (p : ∀ i, ∀ e ∈ E, ¬close T w Y G s e i) :
    ∃ s₀, Free T w Y G s E s₀ := by
  have pick (i : Fin m) (e : Z) : ∃ t : Fin b, e ∈ E →
      ∀ a, ∃ j, w (T.X (s i j) e) < G*RadialMoves.step T Y (s i t) e a := by
    by_cases h : e ∈ E
    · have r := p i e h
      unfold close Stays at r
      push Not at r
      obtain ⟨j,u⟩ := r
      exact ⟨j,fun _ => u⟩
    exact ⟨⟨0,pb⟩,fun l => (h l).elim⟩
  choose f h using pick
  exact ⟨f,h⟩

def row (T : Table S Z n) (s : Fin m → (Fin b ↪o Fin n)) (s₀ : Fin m → Z → Fin b) :
    Table S Z m :=
  ⟨T.l,T.C,fun i e => T.X (s i (s₀ i e)) e⟩

end
end Voronoi.EscapeRows
