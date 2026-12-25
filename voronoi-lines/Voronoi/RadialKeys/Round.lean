import Voronoi.KeyNet.Rounding
import Voronoi.TurnKeys.Data
import Voronoi.RadialMoves.Estimate

/-!
# Round a contact and the assigned diameter together
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

/-- The extra real coordinate is the assigned diameter itself. Its
Lipschitz constant is one, even across a jump in the assignment. -/
def position (S : Sample R3 (some d)) (f : Finset S.label → S.label)
    (w : Finset S.label → ℝ) (i : Finset S.label) := (S.Q i (f i),w i)

theorem sub_dist (x y : ℝ) : x-y ≤ dist x y := by
  rw [Real.dist_eq]
  exact le_abs_self _

theorem round (f : Finset S.label → S.label) (hp : ∀ i ∈ S.M, 0 < w i)
    (a : 0 < η) (b : η ≤ 1) :
    ∃ p, KeyNet.Round S.M (position S f w) (fun i => η*w i) p := by
  apply KeyNet.round
  refine ⟨fun _ m => mul_pos a (hp _ m),fun _ _ => le_rfl,?_,?_⟩
  · intro i m j l
    rw [Prod.dist_eq,position,position]
    refine le_trans ?_ (add_le_add_right (le_max_right ..) _)
    change η*w i ≤ η*w j + dist (w i) (w j)
    have h := mul_le_mul_of_nonneg_left (sub_dist (w i) (w j)) a.le
    linarith only [h,mul_le_of_le_one_left (dist_nonneg (x:=w i) (y:=w j)) b]
  intro i m j l u v
  linarith only [u,v,mul_pos a (hp _ m)]

theorem first (i j : R3 × ℝ) : dist i.1 j.1 ≤ dist i j := by
  rw [Prod.dist_eq]
  exact le_max_left ..

theorem second (i j : R3 × ℝ) : dist i.2 j.2 ≤ dist i j := by
  rw [Prod.dist_eq]
  exact le_max_right ..

end
end Voronoi.RadialKeys
