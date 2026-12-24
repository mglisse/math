import Voronoi.Recursive.Iteration

/-!
# Unweighted form of the graph hypothesis
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

variable [Fintype α]

def Sparse (U : Finset (α × α)) (D : ℕ) :=
  ∀ S : Finset α, (U.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card ≤ D*S.card

theorem layers (p : m ≤ n) : (∑ i ∈ range n, if i < m then 1 else 0 : ℕ) = m := by
  have eq : (range n).filter (· < m) = range m := by
    ext x
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun h => h.trans_le p
  rw [← sum_filter,eq,sum_const,card_range,smul_eq_mul,mul_one]

theorem weighted (s : Sparse U D) : Cheap U D := by
  intro p
  let n := ∑ x, p x
  have b (x) : p x ≤ n := single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have w (i) :
      ∑ e ∈ U, (if i < min (p e.1) (p e.2) then 1 else 0 : ℕ) ≤
        D * ∑ x, (if i < p x then 1 else 0 : ℕ) := by
    rw [← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    simpa only [mem_filter,mem_univ,true_and,lt_min_iff] using s (univ.filter fun x => i < p x)
  have t := sum_le_sum (s:=range n) (fun i _ => w i)
  rw [sum_comm,← mul_sum,sum_comm (s:=range n)] at t
  simpa only [layers (b _),layers ((min_le_left _ _).trans (b _))] using t

theorem unweighted (c : Cheap U D) : Sparse U D := by
  intro S
  have x := c (fun a => if a ∈ S then 1 else 0)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at x
  apply le_trans _ x
  rw [← mul_one (U.filter _).card,← smul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (filter_subset _ _))
  intro e h
  obtain ⟨_,u,v⟩ := mem_filter.mp h
  simp [u,v]

/-- Every common set on b ordered windows has density at most D on
every vertex subset. -/
theorem density (b r : ℕ) :
    ∃ C : ℕ, ∀ ⦃α ι : Type⦄ [Fintype α] [LinearOrder ι]
      {U : Finset (α × α)} {A : α × α → Finset ι}
      {P : α → Finset ι} {T : Finset ι} {D : ℕ},
      Inside U A T → Valid P T → (∀ F ⊆ U, Many F A b → Sparse F D) →
      Charged U A P →
      mass U A ≤ C*(Agreement.steps r T.card+1)*(U.card+D*weight P) := by
  obtain ⟨C,c⟩ := repetition b r
  refine ⟨C,?_⟩
  intro α ι _ _ U A P T D inside valid lim charged
  rw [mul_add,← mul_assoc]
  exact c T.card le_rfl inside valid (fun F h m => weighted (lim _ h m)) charged

end
end Voronoi.Recursive
