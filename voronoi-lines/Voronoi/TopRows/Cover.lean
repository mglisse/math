import Voronoi.TopRows.Pinned

/-!
# Alternating between pressure estimates and radial motion
-/

namespace Voronoi.TopRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps SpatialTree NodeRings Endpoint NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀}
variable {O₀ : Z → Node p} {X₀ P₁ : Fin (n+1) → Z → Node p}
variable {f : Z → S.label × S.label} {I₀ : Z → Finset S.label} {I₁ : Fin n → Z → Finset S.label}
variable {D₁ : Finset S.label → ℝ} {D₀ : ℕ} {P₂ : Z → Node p}

def PinTest (S : Sample R3 (some d)) (D₁ : Finset S.label → ℝ)
    (w : Finset S.label → S.label → S.label → ℝ) (G : ℝ) (L n J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Table S Z n}
    {Y : Z → R3}, Tight T V E L D₁ w Y G → ThinAt V E J

theorem cover {J' : ℕ} (cfg : PathMoves.Gap C G ε K) (pb : 0 < b)
    (test : RadialMoves.Test d L h m J' ε) (bound : PinTest S D₁ w G L b J) :
    Test S D₁ w C K h L (m*b) ((m+1)*(J+J')) := by
  intro Z β _ V E T Y r sz p₀
  obtain ⟨s,win⟩ := EscapeRows.windows (le_refl (m*b))
  exact EscapeRows.cover (fun e i => PathMoves.Fixed (T.pick (s i)) Y (r ∘ s i) G e)
    (fun _ sub i f => bound (tight (restrict p₀ sub (s i)) cfg f))
    (fun _ sub f => PathMoves.moving p₀.toBound cfg win pb test sz sub f)

end
end Voronoi.TopRows
