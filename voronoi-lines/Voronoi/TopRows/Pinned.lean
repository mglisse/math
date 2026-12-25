import Voronoi.TopRows.Test
import Voronoi.PathMoves.Price

/-!
# A close endpoint makes the later length visible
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

structure Tight (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (D₁ : Finset S.label → ℝ) (w : Finset S.label → S.label → S.label → ℝ)
    (Y : Z → R3) (G : ℝ) : Prop extends PathMoves.Pinned T V E L w Y G where
  other : ∀ e ∈ E, dist (T.Q e true) (Y e) ≤ 3*initial T w e
  across : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → D₁ (T.X i e) ≤ assigned T w j z

theorem tight (p₀ : Bound T V E L D₁ w Y r C K) (cfg : PathMoves.Gap C G ε K)
    (f : ∀ e ∈ E, PathMoves.Fixed T Y r G e) : Tight T V E L D₁ w Y G := by
  refine ⟨PathMoves.pinned p₀.toBound cfg f,p₀.other,?_⟩
  intro a e m z u h i j lt
  have sm := PathMoves.small p₀.toBound cfg f u j
  have c := zero_le_one.trans cfg.large
  have kz : 4*C ≤ K := by
    linarith only [cfg.more,mul_le_mul_of_nonneg_left cfg.big c]
  apply le_of_mul_le_mul_left _ (zero_lt_two.trans_le cfg.plenty)
  have pd : 0 ≤ assigned T w j z := by linarith only [sm,p₀.positive _ u j]
  linarith only [p₀.high a e m z u h _ _ lt,mul_le_mul_of_nonneg_right kz pd,
    mul_le_mul_of_nonneg_left sm c]

theorem restrict (p₀ : Bound T V E L D₁ w Y r C K) (l : F ⊆ E) (t : Fin b ↪o Fin n) :
    Bound (T.pick t) V F L D₁ w Y (r ∘ t) C K :=
  ⟨PathMoves.restrict p₀.toBound l t,fun _ m => p₀.other _ (l m),fun _ _ m _ u eq _ _ lt =>
    p₀.high _ _ (l m) _ (l u) eq _ _ (t.strictMono lt)⟩

end
end Voronoi.TopRows
