import Voronoi.Endpoint.Abstract
import Voronoi.Agreement

/-!
# The binary time tree as a system of local orders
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

/-- Use the ordinary packing estimate on the real line. -/
theorem packing_nat (K : ℝ) : ∃ D, Packing ℕ K D := by
  obtain ⟨D,p⟩ := packing ℝ K
  let f : ℕ → ℝ := Nat.cast
  have iso : Isometry f := isometry_iff_dist_eq.mpr fun x y => by
    rw [Nat.dist_eq,Real.dist_eq]
  refine ⟨D,?_⟩
  intro u a pa x S near step
  rw [← card_image_of_injective S iso.injective]
  refine p u a pa (f x) (S.image f) ?_ ?_
  · intro y m
    obtain ⟨z,h,rfl⟩ := mem_image.mp m
    rw [iso.dist_eq]
    exact near z h
  · intro T sub size
    obtain ⟨V,h,rfl⟩ := subset_image_iff.mp sub
    rw [card_image_of_injective V iso.injective] at size
    rw [width,coe_image,iso.diam_image]
    exact step V h size

def cell (t x : ℕ) := x / 2^t * 2^t

theorem cells : cell t h = cell t m ↔ h / 2^t = m / 2^t :=
  ⟨Nat.mul_right_cancel (by positivity),fun l => congrArg (· * 2^t) l⟩

theorem apart_cell (l : cell t h < cell t m) : (2:ℝ)^t ≤ dist (cell t h) (cell t m) := by
  have g : h / 2^t < m / 2^t := lt_of_not_ge fun z => l.not_ge (Nat.mul_le_mul_right _ z)
  have f : cell t h + 2^t ≤ cell t m := by
    simpa [cell, Nat.succ_mul] using Nat.mul_le_mul_right (2^t) g
  rw [Nat.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr l.le)),
    le_sub_iff_add_le,add_comm]
  exact_mod_cast f

def binary (m : ℕ) : NetTree (range m) where
  scale t := 2^t
  pos _ := by positivity
  double _ := by rw [pow_succ,mul_comm]
  point := cell
  first x := by simp [cell]
  sub t x h := mem_range.mpr ((Nat.div_mul_le_self x _).trans_lt (mem_range.mp h))
  near t x _ := by
    have low : cell t x ≤ x := Nat.div_mul_le_self _ _
    have up : x < cell t x + 2^t := Nat.lt_div_mul_add (by positivity)
    rw [Nat.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr low))]
    have u : (x:ℝ) < cell t x + (2:ℝ)^t := by exact_mod_cast up
    linarith [(by positivity : 0 < (2:ℝ)^t)]
  apart t x _ y _ ne := by
    rcases ne.lt_or_gt with a|a
    · exact apart_cell a
    · rw [dist_comm]; exact apart_cell a
  next _ _ _ a := cells.mpr (Synchrony.same_block (cells.mp a) (Nat.le_succ _))

variable [Fintype ι]

def time (_ : α) (i : ι) := index univ i

theorem grows (x : α) : StrictMono (time (ι := ι) x) :=
  fun _ _ h => index_strict univ (mem_univ _) (mem_univ _) h

theorem times (x : α) (i : ι) : time x i < Fintype.card ι :=
  (index_lt (mem_univ i)).trans_eq (card_univ)

def tree : Grid (time (ι := ι) (α := α)) where
  S := range (Fintype.card ι)
  root := binary _
  mem x i := mem_range.mpr (times x i)
  distinct x := (grows x).injective
  clock _ := Equiv.refl _
  between x i j l a b t e := by
    apply cells.mpr
    refine le_antisymm (Nat.div_le_div_right ((grows x).monotone a)) ?_
    exact (Nat.div_le_div_right ((grows x).monotone b)).trans_eq (cells.mp e).symm

theorem comparable (A : α × α → Finset ι) : Comparable time A 1 := by
  intro x y i j _ _
  rw [one_mul]; exact le_rfl

theorem levels [Fintype α] (size : Fintype.card ι ≤ 2^h) :
    (tree (ι := ι) (α := α)).levels.card ≤ h+1 := by
  rw [← card_range (h+1)]
  refine card_le_card ?_
  intro t m
  obtain ⟨⟨x,i,j⟩,_,rfl⟩ := mem_image.mp m
  refine mem_range.mpr (Nat.lt_succ_iff.mpr (tree.le.mpr (cells.mpr ?_)))
  rw [Nat.div_eq_of_lt ((times x i).trans_le size),Nat.div_eq_of_lt ((times x j).trans_le size)]

end
end Voronoi.Recursive
