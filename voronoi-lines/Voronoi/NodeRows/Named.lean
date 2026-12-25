import Voronoi.NodeRows.Read

/-!
# Keeping the names and both anchors in the projected graph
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

def Test (S : Sample R3 (some d)) (name : S.label → S.label → γ)
    (w : Finset S.label → S.label → S.label → ℝ) (C K : ℝ) (h L n J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Table S Z n}
    {Y : Z → R3} {r : Fin n → Z → ℝ}, LocalKeys.Size Z h → StarSelect.Synced name V E T.l →
      Bound T V E L w Y r C K → ThinAt V E J

variable {ι : Type} [Fintype Z] [LinearOrder ι]
variable {g : Z → LocalGrid.Name γ ι}

theorem reduce (c : 0 ≤ C) (k : 2 ≤ K) (test : Test S name w C K h L n J)
    (size : LocalKeys.Size Z h) (copies : LocalGrid.CopiesAt g V L)
    (s : Distances V O₀ X₀ K)
    (core : ∀ e, Allowed S w C π₀ name (labels (g e)) (O₀ e))
    (rows : ∀ i e, Allowed S w C π₀ name (labels (g e)) (X₀ i e)) : ThinAt V univ J := by
  have ok := fun e => (core e).1
  have a := NamedGrid.projected copies ok
  have z := NamedGrid.synced copies ok
  obtain ⟨v,x,u⟩ := read (w:=w) (S:=S) c k s (StarTriples.from_tags a)
    (fun e => (core e).2) (fun i e => (rows i e).2)
  exact test size z u

end
end Voronoi.NodeRows
