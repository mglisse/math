import Voronoi.NodeRings.Centers
import Voronoi.TwoScales.Entries
import Voronoi.RadialMoves.Estimate
import Voronoi.NamedGrid.Vertices
import Voronoi.PathGrid.Data

/-!
# Assigning lengths to individual pairs
-/

namespace Voronoi.NodeRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps SpatialTree NodeRings Endpoint
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀}
variable {O₀ : Z → Node p} {X₀ : Fin (n+1) → Z → Node p}
variable {f : Z → S.label × S.label} {I₀ : Z → Finset S.label} {I₁ : Fin n → Z → Finset S.label}

def assigned (T : Table S Z n) (w : Finset S.label → S.label → S.label → ℝ) (i : Fin n) (e : Z) :=
  w (T.X i e) (T.l e).1 (T.l e).2

def initial (T : Table S Z n) (w : Finset S.label → S.label → S.label → ℝ) (e : Z) :=
  w (T.C e) (T.l e).1 (T.l e).2

/-- Only the two contacts need be close to the observed node. -/
structure Bound (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → S.label → S.label → ℝ) (Y : Z → R3) (r : Fin n → Z → ℝ)
    (C K : ℝ) : Prop extends Seen T V E L, Steps V E Y r K where
  size : ∀ e ∈ E, ∀ i, K*initial T w e ≤ C*r i e
  base : ∀ e ∈ E, dist (T.Q e false) (Y e) ≤ 3*initial T w e
  ring : ∀ e ∈ E, ∀ i a, Ring (Y e) (r i e) (r i e) C (assigned T w i e) (contact T i e a)

def Record (S : Sample R3 (some d)) (w : Finset S.label → S.label → S.label → ℝ)
    (C : ℝ) (f : S.label × S.label) (A : Node p) :=
  ∃ i, TwoScales.Entry S i f.1 f.2 C (w i f.1 f.2) A

def Allowed (S : Sample R3 (some d)) (w : Finset S.label → S.label → S.label → ℝ)
    (C : ℝ) (π₀ : γ → S.label) (name : S.label → S.label → γ) (g : γ × γ) (A : Node p) :=
  NamedGrid.Valid π₀ name g ∧ Record S w C (π₀ g.1,π₀ g.2) A

end
end Voronoi.NodeRows
