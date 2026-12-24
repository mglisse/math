import Voronoi.Runs.Bills

/-!
# The price term counts events before introducing copies
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : β × β → Finset ι} {E F : Finset (β × β)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ} {f : β → α}

theorem paid_total (lim : Test f E A b D) (q : 0 < b) (p : Valid P T) (h : ℕ) :
    ∑ e ∈ E, tally h [] (Paid T (A e) (P (f e.1)) (P (f e.2)) b h) ≤
      2^b*D * (2*listCost b h * weight P) := by
  refine total_bill (T:=T) lim (fun v x => menu T (P x) b h v)
    (fun e => Paid T (A e) (P (f e.1)) (P (f e.2)) b h) ?_ (fun x => menu_budget q (p x) h)
  exact fun v _ e _ m => m.2.mono (history_less T (A e) v (by decide)) Subset.rfl Subset.rfl

theorem admitted_total (lim : Test f E A b D) (q : 0 < b) (p : Valid P T) (h k : ℕ) :
    ∑ e ∈ E, tally h [] (admitted T (A e) (P (f e.1)) (P (f e.2)) b h k) ≤
      2^b*D * (bits h^b * weight P) :=
  total_bill (T:=T) lim (fun v x => blockList T (P x) h k v)
    (fun e => admitted T (A e) (P (f e.1)) (P (f e.2)) b h k)
    (fun _ _ _ _ m => m) (fun x => block_budget q (p x) h k)

theorem critical_total (lim : Test f E A b D) (q : 0 < b) (p : Valid P T)
    (c : Charged E A (P ∘ f)) (h : ℕ) :
    ∑ e ∈ E, tally h [] (Fork T (A e) 2) ≤ maximum b h * E.card +
      branchCost b h * D * weight P := by
  let R := fun e : β × β => Paid T (A e) (P (f e.1)) (P (f e.2)) b h
  calc
    _ ≤ ∑ e ∈ E, (maximum b h + (2*maximum b h+1)*tally h [] (R e)) := by
      refine sum_le_sum fun e m => ?_
      obtain ⟨x,y⟩ := c e m
      exact (credit_tree (v:=[]) (n:=h) (h:=h) (by simp) x (p _) y (p _) b).trans
        (Nat.add_le_add_right (credit_bound ..) _)
    _ = maximum b h * E.card + (2*maximum b h+1) * ∑ e ∈ E, tally h [] (R e) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm E.card,← mul_sum]
    _ ≤ _ := Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ (paid_total lim q p h)).trans_eq (by unfold branchCost; ring)) _

theorem many_edges (size : T.card ≤ 2^h) (q : 0 < b) (w : Inside E A T)
    (p : Valid P T) (c : Charged E A (P ∘ f)) (lim : Test f E A b D) :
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

/-- The factor is identical to that for simple graphs. The additive
term depends on the number of named edges. -/
theorem estimate (size : T.card ≤ 2^h) (q : 0 < b) (w : Inside E A T)
    (p : Valid P T) (c : Charged E A (P ∘ f)) (lim : Test f E A b D) :
    mass E A ≤ factor b h * E.card + factor b h * D * weight P := by
  apply (many_edges size q w p c lim).trans
  unfold factor
  let a := 2+2*pathCost b h
  let d := 2 * (bits h * (2^b * bits h^b))
  have g : 0 ≤ a * branchCost b h * E.card + d * E.card +
      a * (1+maximum b h) * D * weight P := Nat.zero_le _
  dsimp only [a,d] at g
  nlinarith only [g]

end
end Voronoi.Runs
