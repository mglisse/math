import Voronoi.ShortCore.Parts

/-!
# Enlarging the local gap by sampling widely separated steps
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

theorem raised (q : Valid T V E L K) (l : 2 ≤ K) (m : e ∈ E)
    (w : i.val+k < j.val) (a o : Bool) :
    2^k * T.t e i a ≤ T.t e j o :=
  (le_mul_of_one_le_left (mul_nonneg (by positivity) (q.pos e m i a).le) q.large).trans
    (growth q l m w a o)

theorem power_gap (q : Valid T V E L K) (l : 2 ≤ K)
    (start : ∀ i, k < (t i).val) (apart : ∀ ⦃i j⦄, i < j → (t i).val+k+1 < (t j).val) :
    Valid (T.pick t) V E L (2^k) := by
  have p := q.pick t
  refine ⟨p.band,p.copies,one_le_pow₀ (by norm_num),p.core,p.outer,p.pos,?_,?_⟩
  · intro a e m z u h j o
    have d := start j
    let i : Fin n := ⟨0,by omega⟩
    have g : dist (T.data e a) (T.data z a) ≤ T.t e i o :=
      (le_mul_of_one_le_left dist_nonneg q.large).trans (q.adjacent a _ m _ u h i o)
    exact (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (2:ℝ)^k)).trans
      (raised q l m (i:=i) (j:=t j) (by dsimp [i]; omega) o o)
  intro a e m z u h i j lt r s
  have d := apart lt
  let y : Fin n := ⟨(t i).val+k+1,d.trans (t j).isLt⟩
  exact (raised q l m (i:=t i) (j:=y) (k:=k) (Nat.lt_succ_self _) r r).trans
    (q.grow m u h (show y < t j from d) r s)

theorem Long.pick (p : Long T E k) (t : Fin b ↪o Fin n) : Long (T.pick t) E k :=
  fun _ m i => p _ m (t i)

end
end Voronoi.ShortCore
