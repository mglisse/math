import Voronoi.ContactOrder.Shared

/-!
# Uniform error bounds in the long-chord regime
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

structure Far (P : ListData S b K) (H : Finset (Edge S)) (L : ℕ) (η : ℝ)
    : Prop extends P.Valid H L where
  many : 0 < b
  good : 0 < η
  small : η ≤ 1
  gap : ∀ k, P.A.core ≤ η * P.A.lo k
  long : ∀ e ∈ H, ∀ k, P.A.hi k ≤ η * P.D e

namespace Far
variable (u : Far P H L η)
include u

theorem sub (d : F ⊆ H) : Far P F L η :=
  ⟨u.toValid.sub d,u.many,u.good,u.small,u.gap,fun _ h => u.long _ (d h)⟩

theorem pick {n : ℕ} (p : 0 < n) (f : Fin n ↪o Fin b) : Far (P.pick f) H L η :=
  ⟨u.toValid.pick f,p,u.good,u.small,fun k => u.gap (f k),
    fun _ h k => u.long _ h (f k)⟩

theorem scale (k : Fin b) : P.A.core ≤ P.A.lo k :=
  (u.gap k).trans (mul_le_of_le_one_left (P.A.lo_pos k).le u.small)

theorem inside (h : e ∈ H) : P.A.core ≤ η*P.D e :=
  (u.scale ⟨0,u.many⟩).trans ((P.A.valid _).trans (u.long _ h _))

theorem within (h : e ∈ H) : P.A.core ≤ P.D e :=
  (u.inside h).trans (mul_le_of_le_one_left (u.positive h).le u.small)

theorem reach (h : e ∈ H) (g : w ∈ H) (k) (a) : ‖P.V w k a‖ ≤ η*P.D e :=
  (u.length _ g k a).2.trans (u.long _ h k)

theorem tiny (h : e ∈ H) (k a) : P.A.core ≤ η*‖P.V e k a‖ :=
  (u.gap k).trans (mul_le_mul_of_nonneg_left (u.length _ h k a).1 u.good.le)

theorem core_gap (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w) :
    (P.r0 w-P.r0 e)*P.D e ≤ 14*P.A.core := u.between h g p (u.within h)

theorem inequality (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w) (k) :
    2 * inner ℝ (P.V w k a) (P.chordDir e a) +
      (P.r1 w k-P.r0 e)*(P.D e/P.r0 e) ≤ 10*η*‖P.V w k a‖ := by
  have eq : S.X (P.next w k) =
      P.Q w a+S.r (P.next w k) • P.N w a+P.V w k a := by
    change P.X w k = P.Q w a+P.r1 w k • P.N w a+P.V w k a
    rw [P.V_eq,u.center g a,sub_smul]
    abel
  have d : ‖S.Q (P.next w k) (site w a)-P.Q e a‖ ≤ 2*‖P.V w k a‖ := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub
      (S.Q (P.next w k) (site w a)) (P.Q w a) (P.Q e a),u.bound g k a,
      (u.adjacent_at g h p.symm).1,u.scale k,(u.length _ g k a).1]
  refine le_trans (u.pressure h g p (u.outer _ g k).mem ((u.outer _ g k).inc a)
    eq (t:=4*η*‖P.V w k a‖) ?_) ?_
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) d 2,
      mul_le_mul_of_nonneg_left (u.reach h g k a) (norm_nonneg (P.V w k a))]
  · linarith only [u.tiny g k a]

end Far

end
end Voronoi.ContactOrder
