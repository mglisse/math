import Voronoi.Rounding.Plan

/-!
# The price of the directed intervals
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {φ : α → ι → ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

def crowd (B : α × α → Finset ι) (x : α) (t : ι) :=
  univ.filter fun y => t ∈ B (x,y) ∨ t ∈ B (y,x)

def Small (B : α × α → Finset ι) : Prop := ∀ x t, (crowd B x t).card ≤ 4

def atTime (φ : α → ι → ι) (B : α × α → Finset ι) (x : α) (t : ι) :=
  univ.filter fun y => t ∈ (B (x,y) ∪ B (y,x)).image (φ x)

def SmallAt (φ : α → ι → ι) (B : α × α → Finset ι) : Prop :=
  ∀ x t, (atTime φ B x t).card ≤ 4

omit [Fintype ι] in
theorem Small.at_id (l : Small B) : SmallAt (fun _ => id) B := by
  intro x t
  simpa only [atTime,image_id,mem_union,crowd] using l x t

def weightOf (w : α → ι → ℝ) := ∑ x, ∑ t, w x t

def bill (w : α → ι → ℝ) (J : Plan φ B) := ∑ x, ∑ t, w x t * J.degree x t

theorem Plan.total_le (J : Plan φ B) : J.total ≤ 2 * mass univ J.val.1 := by
  calc
    _ ≤ ∑ x, ∑ y, ((J.val.1 (x,y)).card + (J.val.1 (y,x)).card) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_image_le.trans (card_union_le _ _)
    _ = _ := by
      simp only [sum_add_distrib,mass,Fintype.sum_prod_type, two_mul]
      rw [sum_comm (f:=fun x y => (J.val.1 (y,x)).card)]

omit [Fintype α] in
theorem pay_tickets (J : Plan φ B) (pos : ∀ x t, 0 ≤ w x t)
    (pr : J.val.2 = fun x => events (w x)) (x y : α) :
    ∑ t, w x t * J.live x y t ≤
      ((J.tickets x y).card : ℝ) + ∑ i ∈ J.tickets x y, w x i := by
  calc
    _ ≤ ∑ t, ∑ i ∈ J.tickets x y,
        if t ∈ window (J.val.2 x) i then w x t else 0 := by
      refine sum_le_sum fun t _ => ?_
      unfold Plan.live
      have g (i) (_ : i ∈ J.tickets x y) : (0:ℝ) ≤
          if t ∈ window (J.val.2 x) i then w x t else 0 := by
        split <;> first | exact pos _ _ | exact le_rfl
      split
      next h =>
        obtain ⟨i,m,l⟩ := h
        have v := single_le_sum g m
        rw [if_pos l] at v
        rw [mul_one]
        exact v
      next => rw [mul_zero]; exact sum_nonneg g
    _ = ∑ i ∈ J.tickets x y, ∑ t ∈ window (events (w x)) i, w x t := by
      rw [sum_comm,pr]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp
    _ ≤ ∑ i ∈ J.tickets x y, (1 + w x i) :=
      sum_le_sum fun _ _ => cost (pos x) _
    _ = _ := by simp [sum_add_distrib]

theorem extras (J : Plan φ B) (a : ∀ e, J.val.1 e ⊆ B e) (l : SmallAt φ B)
    (pos : ∀ x t, 0 ≤ w x t) (x : α) :
    ∑ y, ∑ i ∈ J.tickets x y, w x i ≤ 4 * ∑ i, w x i := by
  calc
    _ = ∑ i, ∑ y with i ∈ J.tickets x y, w x i := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter]
      simp
    _ ≤ ∑ i, 4 * w x i := by
      refine sum_le_sum fun i _ => ?_
      have sub : (univ.filter fun y => i ∈ J.tickets x y) ⊆ atTime φ B x i := by
        intro y h
        exact mem_filter.mpr ⟨mem_univ _,image_subset_image (union_subset_union (a _) (a _)) (mem_filter.mp h).2⟩
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card sub).trans (l x i)) (pos x i)
    _ = _ := (mul_sum _ _ _).symm

theorem bill_le (J : Plan φ B) (a : ∀ e, J.val.1 e ⊆ B e) (l : SmallAt φ B)
    (pos : ∀ x t, 0 ≤ w x t) (pr : J.val.2 = fun x => events (w x)) :
    bill w J ≤ (J.total : ℝ) + 4 * weightOf w := by
  simp only [bill,Plan.degree,weightOf,Plan.total,Nat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  have z := sum_le_sum (s:=univ) fun y _ => pay_tickets J pos pr x y
  rw [sum_add_distrib] at z
  exact z.trans (add_le_add_right ((extras J a l pos x).trans_eq (mul_sum _ _ _)) _)

end
end Voronoi.Rounding
