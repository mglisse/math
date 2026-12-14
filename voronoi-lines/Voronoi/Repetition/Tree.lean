import Voronoi.Timeline.Partition

/-!
# Binary cells and their ancestors
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

/- The root is the empty list. A child adds a bit at the front, so the
ancestor relation is the suffix relation. -/

/-- The ancestor at depth i (the node itself for larger i). -/
def up (v : List Bool) (i : ℕ) := v.drop (v.length - i)

theorem up_le (v : List Bool) (i : ℕ) : up v i <:+ v := List.drop_suffix ..

theorem up_level (p : i ≤ v.length) : (up v i).length = i := by
  rw [up,List.length_drop]
  omega

@[simp] theorem up_self (v : List Bool) : up v v.length = v := by simp [up]

theorem up_eq (p : w <:+ v) : up v w.length = w := by
  obtain ⟨u,rfl⟩ := p
  simp [up]

theorem up_coherent (p : w <:+ v) (q : i ≤ w.length) : up v i = up w i := by
  obtain ⟨u,rfl⟩ := p
  rw [up,up,List.length_append,show u.length+w.length-i=u.length+(w.length-i) by omega,
    ← List.drop_drop,List.drop_left]

theorem up_mono (p : i ≤ j) (q : j ≤ v.length) : up v i <:+ up v j := by
  rw [up_coherent (up_le v j) (p.trans_eq (up_level q).symm)]
  exact up_le ..

theorem up_step (p : i < v.length) :
    ∃ a : Bool, up v (i+1) = a :: up v i := by
  have e := up_level p
  cases h : up v (i+1) with
  | nil => simp [h] at e
  | cons a t =>
    rw [h,List.length_cons] at e
    have le : t <:+ v := (List.suffix_cons a t).trans (h ▸ up_le v (i+1))
    have r := up_eq le
    rw [show t.length = i by omega] at r
    exact ⟨a,by rw [r]⟩

theorem suffix_chain (p : v <:+ z) (q : w <:+ z) (l : v.length ≤ w.length) :
    v <:+ w := by
  have g := up_mono l q.length_le
  rwa [up_eq p,up_eq q] at g

theorem descent (p : v <:+ w) (q : v.length < w.length) :
    ∃ a : Bool, a :: v <:+ w := by
  obtain ⟨a,h⟩ := up_step q
  rw [up_eq p] at h
  exact ⟨a,h ▸ up_le w (v.length+1)⟩

/-- Nodes strictly above the last level of a tree of height h rooted at v. -/
def tree : ℕ → List Bool → Finset (List Bool)
  | 0, _ => ∅
  | h+1, v => insert v (tree h (false :: v) ∪ tree h (true :: v))

theorem mem_tree : w ∈ tree h v ↔ v <:+ w ∧ w.length < v.length + h := by
  induction h generalizing v with
  | zero =>
    simp only [tree,notMem_empty,false_iff,add_zero]
    exact fun ⟨a,b⟩ => b.not_ge a.length_le
  | succ h ih =>
    rw [tree,mem_insert,mem_union,ih,ih,List.length_cons,List.length_cons]
    constructor
    · rintro (rfl | ⟨p,q⟩ | ⟨p,q⟩)
      · exact ⟨List.suffix_rfl,by omega⟩
      · exact ⟨(List.suffix_cons ..).trans p,by omega⟩
      · exact ⟨(List.suffix_cons ..).trans p,by omega⟩
    rintro ⟨p,q⟩
    rcases p.length_le.eq_or_lt with l | l
    · exact .inl (p.eq_of_length l).symm
    obtain ⟨a,r⟩ := descent p l
    cases a
    · exact .inr (.inl ⟨r,by omega⟩)
    · exact .inr (.inr ⟨r,by omega⟩)

theorem mem_root : w ∈ tree h [] ↔ w.length < h := by simp [mem_tree]

theorem no_parent (h : ℕ) (v : List Bool) (a : Bool) : v ∉ tree h (a :: v) := by
  intro m
  have e := (mem_tree.mp m).1.length_le
  simp at e

theorem separated_trees (h : ℕ) (v : List Bool) :
    Disjoint (tree h (false :: v)) (tree h (true :: v)) := by
  refine disjoint_left.mpr fun w u r => ?_
  have e := (suffix_chain (mem_tree.mp u).1 (mem_tree.mp r).1 (by simp)).eq_of_length (by simp)
  simp at e

theorem sum_tree (h : ℕ) (v : List Bool) (f : List Bool → ℕ) :
    ∑ w ∈ tree (h+1) v, f w =
      f v + ((∑ w ∈ tree h (false :: v), f w) + ∑ w ∈ tree h (true :: v), f w) := by
  rw [tree,sum_insert (by simp [no_parent]),sum_union (separated_trees ..)]

end
end Voronoi.Repetition
