import Voronoi.ForwardFeet.Class

/-!
# Height strictly increases between incident edges
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

theorem grow (q : Valid T V E L K) (g : Scale c η) (h : 1 ≤ η*K)
    (m : x ∈ E) (l : y ∈ E) (same : V a x = V a y) (t : i < j) (o u) :
    T.t x i o ≤ η*T.t y j u := by
  have v := mul_le_mul_of_nonneg_left (q.later a x m y l same i j t o u) g.step.le
  linarith only [v,mul_le_mul_of_nonneg_right h (q.pos x m i o).le]

theorem near (q : Valid T V E L K) (h : 1 ≤ η*K)
    (m : x ∈ E) (l : y ∈ E) (same : V a x = V a y) (j : Fin n) (unit : ‖N‖ = 1) :
    inner ℝ (T.Q x a) N - inner ℝ (T.Q y a) N ≤ η*T.t y j false := by
  have t := q.close h l m same.symm j false
  rw [dist_comm,Table.data,Table.data,Prod.dist_eq] at t
  have z : dist (T.Q x a) (T.Q y a) ≤ η*T.t y j false := (max_le_iff.mp t).1
  rw [dist_eq_norm] at z
  exact (ForwardFeet.read unit _ _).trans z

theorem adjacent (q : Valid T V E L K) (g : Scale c η) (h : 1 ≤ η*K)
    (p : Short T E η) (unit : ‖N‖ = 1) (w : Advance T E η N)
    (m : x ∈ E) (l : y ∈ E) (same : V a x = V a y) (t : i < j) (o u : Bool) :
    inner ℝ (contact T i x o) N < inner ℝ (contact T j y u) N := by
  linarith only [ForwardFeet.upper q g p m i a o unit,
    ForwardFeet.lower p l j a u unit w,near q h m l same j unit,
    grow q g h m l same t false false,mul_pos g.step (q.pos y l j false)]

end
end Voronoi.SlabWalk
