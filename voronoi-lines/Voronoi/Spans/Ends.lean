import Voronoi.Spans.Hits

/-!
# The two endpoints of a directed interval
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable (f : Flow B C D)

/-- Include the start itself to give a value on unused triples. -/
def served (x y : α) (s : ι) :=
  insert s (univ.filter fun t => 1 ≤ 2 * f.live x y t ∧ f.first x y t = s)

def last (x y : α) (s : ι) :=
  (served f x y s).max' ⟨s,mem_insert_self _ _⟩

theorem le_last (l : 1 ≤ 2 * f.live x y t) :
    t ≤ last f x y (f.first x y t) :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,l,rfl⟩))

theorem active (l : 1 ≤ 2 * f.live x y t) (p : f.first x y t ≤ u)
    (q : u ≤ last f x y (f.first x y t)) : y ∈ f.out u x := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have r : last f x y (f.first x y t) ∈ served f x y (f.first x y t) := max'_mem _ _
  rcases mem_insert.mp r with e|m
  · exact f.warm l p ((q.trans_eq e).trans (f.first_le _ _ _))
  obtain ⟨h,z⟩ := (mem_filter.mp m).2
  exact f.warm h (z.trans_le p) q

theorem is_copy {s : ι} (h : s ∈ f.slots x y) : (s,x,y) ∈ f.copies :=
  mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_image_of_mem (fun i => (i,(x,y))) h⟩

def ends (x y : α) :=
  f.slots x y ∪ (f.slots x y).image (last f x y)

def points (e : α × α) := ends f e.1 e.2 ∪ ends f e.2 e.1

theorem ends_size (x y : α) : ((ends f x y).card : ℝ) ≤ 8 * f.amount x y := by
  have le : (ends f x y).card ≤ (f.slots x y).card + (f.slots x y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have w := Nat.cast_le (α:=ℝ) |>.mpr le
  rw [Nat.cast_add] at w
  linarith only [w,f.slots_size x y]

theorem points_size : (∑ e, (points f e).card) ≤ 16*C := by
  have b : (∑ x, ∑ y, ((ends f x y).card : ℝ)) ≤ 8 * C := by
    refine le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => ends_size f x y))) ?_
    simp_rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left f.budget (by norm_num)
  have c : ∑ x, ∑ y, (ends f x y).card ≤ 8 * C := by exact_mod_cast b
  refine (sum_le_sum (fun e _ => card_union_le (ends f e.1 e.2) (ends f e.2 e.1))).trans ?_
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm (f:=fun x y => (ends f y x).card)]
  exact (Nat.add_le_add c c).trans_eq (by ring)

end
end Voronoi.Spans
