import Voronoi.NodeRows.Bound

/-!
# From entries of the spatial table to measured steps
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

theorem measure [Fintype Z] (c : 0 ≤ C) (k : 2 ≤ K)
    (s : Distances V O₀ X₀ K) (copies : StarTriples.Bounded V T.l univ L)
    (core : ∀ e, TwoScales.Entry S (T.C e) (T.l e).1 (T.l e).2 C (initial T w e) (O₀ e))
    (rows : ∀ i e, TwoScales.Entry S (T.X i e) (T.l e).1 (T.l e).2 C
      (assigned T w i e) (X₀ i.succ e)) :
    Bound T V univ L w (fun e => (O₀ e).center) (rad O₀ X₀) C K := by
  refine ⟨⟨copies,fun _ _ => (core _).hit,fun _ _ _ => (rows _ _).hit⟩,
    s.steps (by linarith only [k]),?_,?_,?_⟩
  · intro e _ i
    exact s.start k e i c ((core e).near _ (.inl rfl))
  · intro e _
    exact ((core e).near _ (.inl rfl)).2.2
  intro e _ i a
  apply s.ring k e i c
  apply (rows i e).near
  cases a
  · exact .inl rfl
  exact .inr rfl

end
end Voronoi.NodeRows
