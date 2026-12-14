import Voronoi.Repetition.Project
import Voronoi.Repetition.Critical

/-!
# The repetition estimate with a polynomial in the binary length of the height
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {V : Finset ι}

def pathCost (b h : ℕ) := 1 + bits h*(bits h + 1)^b

theorem peels_bound (size : T.card ≤ 2^h) (q : 0 < b) (x : Separated S U) (s : U ⊆ T)
    (y : Separated S V) (t : V ⊆ T) (a : Bool) :
    tally h [] (Peel T S a) ≤ pathCost b h * (endsAt T S h).card +
      ∑ k ∈ range (bits h), tally h [] (admitted T S U V b h k) := by
  refine (paths_cover size S a).trans ?_
  have p : ∀ z ∈ endsAt T S h, ∀ i ∈ path T S h a z, i ≤ h :=
    fun z mz _ m => (mem_path.mp m).1.le.trans (mem_end.mp mz).1.le
  refine le_trans (sum_le_sum fun z mz => levels_count (p z mz) b) ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm (endsAt T S h).card,sum_comm]
  exact Nat.add_le_add_left (sum_le_sum fun k _ => charge_rows q x s y t k h a) _

/-- All occurrences of a single edge. -/
theorem one_edge (size : T.card ≤ 2^h) (q : 0 < b) (w : S ⊆ T)
    (x : Separated S U) (s : U ⊆ T) (y : Separated S V) (t : V ⊆ T) :
    S.card ≤ (2+2*pathCost b h)*(1+tally h [] (Fork T S 2)) +
      2 * ∑ k ∈ range (bits h), tally h [] (admitted T S U V b h k) := by
  refine (splits_le w size).trans ?_
  rw [split_count]
  have l := peels_bound size q x s y t false
  have r := peels_bound size q x s y t true
  have c := ends_bound size S
  nlinarith only [c,l,r, Nat.mul_le_mul_left (pathCost b h) c]

theorem many_edges (size : T.card ≤ 2^h) (q : 0 < b) (w : Inside E A T)
    (p : Valid P T) (c : Charged E A P) (lim : Limit E A b D) :
    mass E A ≤ (2+2*pathCost b h) *
      (E.card + (maximum b h * E.card + branchCost b h * D * weight P)) +
      2 * (bits h * (2^b*D * (bits h^b * weight P))) := by
  refine le_trans (sum_le_sum fun e he =>
    one_edge size q (w _ he) (c e he).1 (p _) (c e he).2 (p _)) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (critical_total lim q p c h) _)) (Nat.mul_le_mul_left _ ?_)
  simpa only [sum_const,card_range,smul_eq_mul] using
    sum_le_sum (s:=range (bits h)) (fun k _ => admitted_total lim q p h k)

/-- All parameters except the number of required intervals enter this
factor through bits h. -/
def factor (b h : ℕ) :=
  (2+2*pathCost b h) * (1+maximum b h + branchCost b h) + 2 * (bits h * (2^b * bits h^b))

theorem estimate (q : 0 < b) (h : ℕ) :
    Estimate b (2^h) (factor b h) (factor b h) := by
  intro α ι _ _ E A P T D size w p lim c
  apply (many_edges size q w p c lim).trans
  unfold factor
  let a := 2+2*pathCost b h
  let d := 2 * (bits h * (2^b * bits h^b))
  have g : 0 ≤ a * branchCost b h * E.card + d * E.card +
      a * (1+maximum b h) * D * weight P := Nat.zero_le _
  dsimp only [a,d] at g
  nlinarith only [g]

end
end Voronoi.Repetition
