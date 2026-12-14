import Voronoi.Perturb.GridChoice

/-!
# Finite counting by witnesses and dyadic ranges
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

variable {β : Type} {A : Finset α} {Y : Finset β} {P : α → β → Prop}
variable {cost : β → ℕ} {f : α → β}

theorem transpose (A : Finset α) (Y : Finset β) (P : α → β → Prop) :
    ∑ i ∈ A, (Y.filter (P i)).card = ∑ j ∈ Y, (A.filter fun i => P i j).card := by
  simpa only [sum_boole,Nat.cast_id] using
    sum_comm (s:=A) (t:=Y) (f:=fun i j => if P i j then 1 else (0:ℕ))

theorem pay_by (has : ∀ i ∈ A, ∃ y ∈ Y, P i y)
    (bound : ∀ y ∈ Y, (A.filter fun i => P i y).card ≤ cost y) :
    A.card ≤ ∑ y ∈ Y, cost y := by
  have one (i) (hi : i ∈ A) : 1 ≤ (Y.filter (P i)).card := by
    obtain ⟨y,m,g⟩ := has i hi
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨m,g⟩⟩
  have e := Finset.sum_le_sum one
  rw [transpose] at e
  simpa using e.trans (Finset.sum_le_sum bound)

theorem pay_flat (has : ∀ i ∈ A, ∃ y ∈ Y, P i y)
    (bound : ∀ y ∈ Y, (A.filter fun i => P i y).card ≤ n) : A.card ≤ Y.card * n := by
  simpa using pay_by has (cost:=fun _ => n) bound

theorem pay_one (has : ∀ i ∈ A, ∃ y ∈ Y, P i y)
    (inj : ∀ i ∈ A, ∀ j ∈ A, ∀ y ∈ Y, P i y → P j y → i = j) : A.card ≤ Y.card := by
  refine (pay_flat has (n:=1) ?_).trans_eq (mul_one _)
  intro y m
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  exact inj i a j c y m b d

theorem pay_map [DecidableEq β] (h : ∀ i ∈ A, f i ∈ Y)
    (bound : ∀ y ∈ Y, (A.filter fun i => f i = y).card ≤ n) : A.card ≤ Y.card * n :=
  (Finset.card_le_mul_card_image_of_maps_to h n bound).trans_eq (mul_comm _ _)

theorem pay_image [DecidableEq β] (f : α → β)
    (bound : ∀ y ∈ A.image f, (A.filter fun i => f i = y).card ≤ n) :
    A.card ≤ (A.image f).card * n := pay_map (fun _ m => mem_image_of_mem f m) bound

theorem pay_finite [Fintype β] [DecidableEq β] (f : α → β)
    (bound : ∀ y, (A.filter fun i => f i = y).card ≤ n) :
    A.card ≤ Fintype.card β * n := by
  rw [← card_univ]
  exact pay_map (f:=f) (fun _ _ => mem_univ _) (fun y _ => bound y)

theorem sum_flat {mass : α → ℕ} (h : ∀ i ∈ A, mass i ≤ d) :
    ∑ i ∈ A, mass i ≤ A.card * d :=
  (Finset.sum_le_sum h).trans_eq (by simp)

theorem bins {size mass : α → ℕ} {h : ℕ} (log : Nat.log 2 h + 1 ≤ d)
    (range : ∀ i ∈ A, 0 < size i ∧ size i ≤ h)
    (bound : ∀ b : ℕ, 0 < b → b ≤ h → ∀ B ⊆ A,
      (∀ i ∈ B, b ≤ size i ∧ size i < 2*b) → ∑ i ∈ B, mass i ≤ n) :
    ∑ i ∈ A, mass i ≤ d*n := by
  let k := fun i => Nat.log 2 (size i)
  have f (i) (hi : i ∈ A) : k i ∈ Finset.range d :=
    mem_range.mpr ((Nat.log_mono_right (range i hi).2).trans_lt (by omega))
  rw [← Finset.sum_fiberwise_of_maps_to f mass]
  refine (sum_flat ?_).trans_eq (by rw [card_range])
  intro u _
  let Y := A.filter fun i => k i = u
  by_cases ne : Y.Nonempty
  · have g (i) (m : i ∈ Y) : 2^u ≤ size i ∧ size i < 2*2^u := by
      obtain ⟨a,b⟩ := mem_filter.mp m
      rw [← b]
      exact ⟨Nat.pow_log_le_self _ (range i a).1.ne',
        by simpa only [k,pow_succ',Nat.succ_eq_add_one] using
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (size i)⟩
    obtain ⟨i,m⟩ := ne
    exact bound (2^u) (by positivity) ((g i m).1.trans (range _ (mem_filter.mp m).1).2)
      Y (Finset.filter_subset _ _) g
  · change ∑ i ∈ Y, mass i ≤ n
    simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end Voronoi.Arbitrary
