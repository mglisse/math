import Voronoi.NodeRows.Setup

/-!
# Reading a mark at each of the selected nodes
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

theorem read [Fintype Z] (c : 0 ≤ C) (k : 2 ≤ K)
    (s : Distances V O₀ X₀ K) (copies : StarTriples.Bounded V f univ L)
    (core : ∀ e, Record S w C (f e) (O₀ e))
    (rows : ∀ i e, Record S w C (f e) (X₀ i e)) :
    ∃ (I₀ : Z → Finset S.label) (I₁ : Fin n → Z → Finset S.label),
      Bound (⟨f,I₀,I₁⟩ : Table S Z n) V univ L w
        (fun e => (O₀ e).center) (rad O₀ X₀) C K := by
  choose v l using core
  choose x h using fun (i : Fin n) e => rows i.succ e
  exact ⟨v,x,measure c k s copies l h⟩

end
end Voronoi.NodeRows
