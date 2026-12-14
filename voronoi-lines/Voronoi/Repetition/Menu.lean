import Voronoi.Repetition.Light

/-!
# Paying for all usable branch histories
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

def listCost (b h : ℕ) := ((bits h*b+2)*(bits h+1))^b

theorem menu_size (p : Fork T U 1 v) (b h : ℕ) :
    (menu T U b h v).card ≤ (options T U b h v).card * (bits h+1) + bits h := by
  rw [menu,if_pos p]
  exact (card_union_le ..).trans (Nat.add_le_add (extend_size ..) (windows_size ..))

theorem menu_cost (q : 0 < b) (t : v.length < h) (T U : Finset ι) :
    (menu T U b h v).card^b ≤
      listCost b h * (if Fork T U 1 v then 1 else 0) +
      listCost b h * (threshold b h * (if Fork T U (threshold b h) v then 1 else 0)) := by
  by_cases p : Fork T U 1 v
  · have g := menu_size p b h
    rw [options] at g
    by_cases c : Fork T U (threshold b h) v
    · rw [if_pos c,card_range] at g
      rw [if_pos c,mul_one]
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (Nat.mul_le_mul_left _ (threshold_covers b h))
      rw [listCost,← mul_pow]
      apply Nat.pow_le_pow_left
      refine g.trans ?_
      calc
        _ ≤ 2*(bits h+1)*h := by nlinarith only [Nat.succ_le_of_lt (by omega : 0 < h),Nat.zero_le (bits h)]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [if_neg c] at g
      have m := light_count b h ((by decide : 0 < 2*1).trans_le p.size)
      rw [if_pos p,mul_one]
      refine le_trans ?_ (Nat.le_add_right _ _)
      apply Nat.pow_le_pow_left
      exact g.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _).trans
        (by nlinarith only [Nat.zero_le (bits h)]))
  · simp [menu,p,zero_pow q.ne']

theorem menu_budget (q : 0 < b) (p : U ⊆ T) (h : ℕ) :
    ∑ v ∈ tree h [], (menu T U b h v).card^b ≤ 2*listCost b h*U.card := by
  refine le_trans (sum_le_sum fun v m => menu_cost q (mem_root.mp m) T U) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← tally_sum,← tally_sum]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (branching p _))
    (Nat.mul_le_mul_left _ (forks_le p _ _))).trans_eq (by ring)

/-- A split with both sides continuing can use either the backward
distance test or the light-step test. -/
def Paid (T S U V : Finset ι) (b h : ℕ) (v : List Bool) :=
  Fork T S 2 v ∧
  Pass b (history T S 2 v) (menu T U b h v) (menu T V b h v)

theorem paid_total (lim : Limit E A b D) (q : 0 < b) (p : Valid P T) (h : ℕ) :
    ∑ e ∈ E, tally h [] (Paid T (A e) (P e.1) (P e.2) b h) ≤
      2^b*D * (2*listCost b h * weight P) := by
  refine total_bill (T:=T) lim (fun v x => menu T (P x) b h v)
    (fun e => Paid T (A e) (P e.1) (P e.2) b h) ?_ (fun x => menu_budget q (p x) h)
  exact fun v _ e _ m => m.2.mono (history_less T (A e) v (by decide)) Subset.rfl Subset.rfl

theorem paid_wide (g : Fork T S 2 v) (x : Fork T U 1 v) (y : Fork T V 1 v)
    (l : v.length ≤ h) (a : b ≤ (bands (history T S 2 v) v.length).card) :
    Paid T S U V b h v := by
  refine ⟨g,?_⟩
  rw [menu,menu,if_pos x,if_pos y]
  exact (pass_bands l a).mono Subset.rfl subset_union_right subset_union_right

theorem paid_options (g : Fork T S 2 v) (x : Fork T U 1 v) (y : Fork T V 1 v)
    (a : Pass b (history T S 2 v) (extendCuts h (options T U b h v))
      (extendCuts h (options T V b h v))) : Paid T S U V b h v := by
  refine ⟨g,?_⟩
  rw [menu,menu,if_pos x,if_pos y]
  exact a.mono Subset.rfl subset_union_left subset_union_left

end
end Voronoi.Repetition
