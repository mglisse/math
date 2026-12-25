import Voronoi.TopRows.Cover

/-!
# The price of reading both scales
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

open Tier

theorem price (d : ℕ) (pc : 1 ≤ C) (pg : 1 ≤ G) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ L b J, 0 < b →
      ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
        ∀ {S : Sample R3 (some d)} {D₁ : Finset S.label → ℝ}
          {w : Finset S.label → S.label → S.label → ℝ} {h : ℕ},
          PinTest S D₁ w G L b J → Test S D₁ w C K h L (x h) (y h) := by
  obtain ⟨ε,cfg,r⟩ := RadialMoves.estimate
  obtain ⟨K,z⟩ := PathMoves.gap pc pg cfg
  refine ⟨K,z.plenty,?_⟩
  intro L b J t
  obtain ⟨x,y,u,v,s⟩ := r d L
  exact ⟨_,_,u.mul (.const b),(u.rise.add (.const 1)).mul ((Rate.const J).add v),
    fun b => cover z t (s _) b⟩

end
end Voronoi.TopRows
