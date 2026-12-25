import Voronoi.ShortCore.Statement

/-!
# An arbitrary power of two from a prescribed number of intervening steps
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

theorem growth (q : Valid T V E L K) (l : 2 ≤ K) (m : e ∈ E)
    (t : i.val+k < j.val) (a o : Bool) :
    K * (2^k * T.t e i a) ≤ T.t e j o := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,one_mul]
    exact q.later false e m e m rfl _ _ (show i < j from t) _ _
  | succ k ih =>
    let u : Fin n := ⟨i.val+1,by omega⟩
    have d : 2*T.t e i a ≤ T.t e u a :=
      (mul_le_mul_of_nonneg_right l (q.pos e m i a).le).trans
        (q.later false e m e m rfl _ _ (show i < u from Nat.lt_succ_self _) _ _)
    rw [pow_succ,mul_assoc (2^k)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity))
      (show 0 ≤ K by linarith)).trans (ih (i:=u) (by dsimp [u]; omega))

theorem late (P : Plan d η G) (q : Valid T V E L K) (h : G ≤ K) (m : e ∈ E)
    (t : i.val+k < j.val) (a o : Bool) :
    2^k * T.t e i a ≤ η*T.t e j o := by
  have b := P.gap.trans (mul_le_mul_of_nonneg_left h P.step.le)
  have x := mul_le_mul_of_nonneg_right b
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) (q.pos e m i a).le)
  linarith only [x,mul_le_mul_of_nonneg_left (growth q (P.grow.trans h) m t a o) P.step.le]

end
end Voronoi.ShortCore
