import Voronoi.Runs.Costs

/-!
# Allowing copies in the cut-list estimates
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : β × β → Finset ι} {E F : Finset (β × β)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ} {f : β → α}

theorem bill_word (lim : Test f E A b D) (Q : α → Finset ℕ)
    (T : Finset ι) (v : List Bool) (u : Fin b → ℕ) :
    ∑ e ∈ E, (if Accept (history T (A e) 1 v) u ∧ u ∈ words b (Q (f e.1)) ∧
        u ∈ words b (Q (f e.2)) then 1 else 0) ≤
      2^b*D * ∑ x, if u ∈ words b (Q x) then 1 else 0 := by
  let F := E.filter (fun e => Accept (history T (A e) 1 v) u)
  have pay : Cost f F (2^b*D) :=
    common_limit (u:=u) (T:=T) (v:=v) lim (filter_subset _ _) fun _ r => (mem_filter.mp r).2
  refine le_trans ?_ (pay (fun x => if u ∈ words b (Q x) then 1 else 0))
  dsimp only [F]
  rw [sum_filter]
  refine sum_le_sum fun e _ => ?_
  split_ifs <;> simp_all

theorem bill (lim : Test f E A b D) (Q : α → Finset ℕ)
    (R : β × β → Prop) (p : ∀ e ∈ E, R e →
      Pass b (history T (A e) 1 v) (Q (f e.1)) (Q (f e.2))) :
    ∑ e ∈ E, (if R e then 1 else 0) ≤ 2^b*D * ∑ x, (Q x).card^b := by
  let C := (univ : Finset α).biUnion (fun x => words b (Q x))
  let a := fun e u => if Accept (history T (A e) 1 v) u ∧ u ∈ words b (Q (f e.1)) ∧
      u ∈ words b (Q (f e.2)) then 1 else 0
  calc
    _ ≤ ∑ e ∈ E, ∑ u ∈ C, a e u := by
      refine sum_le_sum fun e m => ?_
      split
      · next g =>
        obtain ⟨u,t,l,r⟩ := p _ m g
        have mx := mem_words.mpr l
        have bC : u ∈ C := mem_biUnion.mpr ⟨f e.1,mem_univ _,mx⟩
        have hit : a e u = 1 := if_pos ⟨t,mx,mem_words.mpr r⟩
        exact hit.symm.le.trans (single_le_sum (f:=a e) (fun _ _ => Nat.zero_le _) bC)
      · exact Nat.zero_le _
    _ = ∑ u ∈ C, ∑ e ∈ E, a e u := sum_comm
    _ ≤ ∑ u ∈ C, 2^b*D * ∑ x, if u ∈ words b (Q x) then 1 else 0 :=
      sum_le_sum fun u _ => bill_word lim Q T v u
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply Nat.mul_le_mul_left
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← words_size]
      exact card_le_card fun _ h => (mem_filter.mp h).2

/-- An estimate that can be summed in either order. -/
theorem total_bill (lim : Test f E A b D) (Q : List Bool → α → Finset ℕ)
    (R : β × β → List Bool → Prop)
    (p : ∀ v ∈ tree h [], ∀ e ∈ E, R e v →
      Pass b (history T (A e) 1 v) (Q v (f e.1)) (Q v (f e.2)))
    (c : ∀ x, ∑ v ∈ tree h [], (Q v x).card^b ≤ X * (P x).card) :
    ∑ e ∈ E, tally h [] (R e) ≤ 2^b*D * (X * weight P) := by
  simp only [tally_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun v mv => bill lim (Q v) (fun e => R e v) (p v mv))) ?_
  rw [← mul_sum,sum_comm,weight]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact sum_le_sum fun x _ => c x

end
end Voronoi.Runs
