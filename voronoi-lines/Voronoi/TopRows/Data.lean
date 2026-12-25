import Voronoi.NodeRows.Setup
import Voronoi.TopPicks.Select

/-!
# Reading an upper bound on the scale at the start of each path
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

def Record (S : Sample R3 (some d)) (D₁ : Finset S.label → ℝ)
    (w : Finset S.label → S.label → S.label → ℝ) (C : ℝ)
    (f : S.label × S.label) (A B : Node p) :=
  ∃ i, TwoScales.Entry S i f.1 f.2 C (w i f.1 f.2) B ∧ D₁ i ≤ C*A.radius

/-- An earlier upper scale is controlled even on another incident edge. -/
structure Bound (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (D₁ : Finset S.label → ℝ) (w : Finset S.label → S.label → S.label → ℝ)
    (Y : Z → R3) (r : Fin n → Z → ℝ) (C K : ℝ) : Prop
    extends NodeRows.Bound T V E L w Y r C K where
  other : ∀ e ∈ E, dist (T.Q e true) (Y e) ≤ 3*initial T w e
  high : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → K*D₁ (T.X i e) ≤ C*r j z

def Test (S : Sample R3 (some d)) (D₁ : Finset S.label → ℝ)
    (w : Finset S.label → S.label → S.label → ℝ) (C K : ℝ) (h L n J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Table S Z n}
    {Y : Z → R3} {r : Fin n → Z → ℝ}, LocalKeys.Size Z h →
      Bound T V E L D₁ w Y r C K → ThinAt V E J

end
end Voronoi.TopRows
