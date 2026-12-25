import Voronoi.TopRows.Data

/-!
# Combining the two measurements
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

theorem read [Fintype Z] (c : 0 ≤ C) (k : 2 ≤ K)
    (s : TopPicks.Retained V O₀ X₀ P₁ K) (copies : StarTriples.Bounded V f univ L)
    (core : ∀ e, Record S D₁ w C (f e) (P₂ e) (O₀ e))
    (rows : ∀ i e, Record S D₁ w C (f e) (P₁ i e) (X₀ i e)) :
    ∃ (I₀ : Z → Finset S.label) (I₁ : Fin n → Z → Finset S.label),
      Bound (⟨f,I₀,I₁⟩ : Table S Z n) V univ L D₁ w
        (fun e => (O₀ e).center) (rad O₀ X₀) C K := by
  choose v l _ using core
  choose x h b using fun (i : Fin n) e => rows i.succ e
  refine ⟨v,x,measure c k s.toDistances copies l h,fun e _ => ((l e).near _ (.inr rfl)).2.2,?_⟩
  intro a e _ z _ same i j lt
  have g := s.higher a e z same _ _ (Fin.succ_lt_succ_iff.mpr lt)
  exact (mul_le_mul_of_nonneg_left (b i e) (by linarith only [k] : 0 ≤ K)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left g c))

end
end Voronoi.TopRows
