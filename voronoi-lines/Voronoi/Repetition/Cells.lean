import Voronoi.Repetition.Tree

/-!
# The ordered binary subdivision of the times
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

private theorem halves (T : Finset ι) :
    ∃ z : ι → ℕ, Blocks T (range 2) z ∧
      ∀ j ∈ range 2, (part z j T).card ≤ max 1 ((T.card+1)/2) :=
  partition (by omega) (by omega)

def code (T : Finset ι) := (halves T).choose

theorem code_ok (T : Finset ι) : Blocks T (range 2) (code T) :=
  (halves T).choose_spec.1

def cell (T : Finset ι) : List Bool → Finset ι
  | [] => T
  | a :: v => part (code (cell T v)) a.toNat (cell T v)

theorem cell_sub (T : Finset ι) (p : v <:+ w) : cell T w ⊆ cell T v := by
  induction w with
  | nil => rw [p.eq_of_length_le (by simp)]
  | cons a w ih =>
    rcases List.suffix_cons_iff.mp p with rfl | s
    · exact Subset.rfl
    rw [cell]
    exact (part_sub ..).trans (ih s)

theorem cell_sizes (p : T.card ≤ 2^h) (v : List Bool) :
    (cell T v).card ≤ 2^(h-v.length) := by
  induction v with
  | nil => simpa [cell] using p
  | cons a v ih =>
    rw [cell,List.length_cons]
    refine ((halves _).choose_spec.2 a.toNat (by cases a <;> decide)).trans ?_
    have pos : 0 < 2^(h-(v.length+1)) := by positivity
    have e := Nat.pow_le_pow_right (n:=2) (by decide)
      (show h-v.length ≤ h-(v.length+1)+1 by omega)
    rw [pow_succ] at e
    omega

theorem cell_between {x y z : ι} (l : x ∈ cell T w) (r : z ∈ cell T w)
    (u : y ∈ T) (p : x ≤ y) (q : y ≤ z) : y ∈ cell T w := by
  induction w with
  | nil => exact u
  | cons a w ih =>
    rw [cell] at l r ⊢
    obtain ⟨lx,ex⟩ := mem_part.mp l
    obtain ⟨rz,ez⟩ := mem_part.mp r
    have m := ih lx rz
    exact mem_part.mpr ⟨m,le_antisymm (((code_ok _).sorted m rz q).trans_eq ez)
      (ex.symm.trans_le ((code_ok _).sorted lx m p))⟩

theorem cell_lt {x y : ι} (l : x ∈ cell T (false :: v)) (r : y ∈ cell T (true :: v)) :
    x < y := by
  rw [cell] at l r
  obtain ⟨lx,ex⟩ := mem_part.mp l
  obtain ⟨ry,ey⟩ := mem_part.mp r
  exact (code_ok _).less lx ry (by rw [ex,ey]; decide)

theorem cell_child {x : ι} (p : x ∈ cell T v) : ∃ a : Bool, x ∈ cell T (a :: v) := by
  have s := mem_range.mp ((code_ok _).cover x p)
  rcases (show code (cell T v) x = 0 ∨ code (cell T v) x = 1 by omega) with m | m
  · exact ⟨false,by rw [cell]; exact mem_part.mpr ⟨p,m⟩⟩
  · exact ⟨true,by rw [cell]; exact mem_part.mpr ⟨p,m⟩⟩

/-- Count a set of times inside a cell. -/
def pop (T S : Finset ι) (v : List Bool) := (cell T v ∩ S).card

theorem pop_root (p : S ⊆ T) : pop T S [] = S.card := by
  rw [pop,cell,inter_eq_right.mpr p]

theorem pop_pos : 0 < pop T S v ↔ ∃ x ∈ S, x ∈ cell T v := by
  simp [pop,card_pos,Finset.Nonempty,and_comm]

theorem pop_mono (T S : Finset ι) (p : v <:+ w) : pop T S w ≤ pop T S v :=
  card_le_card (inter_subset_inter (cell_sub T p) Subset.rfl)

theorem pop_add (T S : Finset ι) (v : List Bool) :
    pop T S v = pop T S (false :: v) + pop T S (true :: v) := by
  have e : cell T v ∩ S = (cell T (false :: v) ∩ S) ∪ (cell T (true :: v) ∩ S) := by
    refine Subset.antisymm ?_ (union_subset
      (inter_subset_inter (cell_sub T (List.suffix_cons ..)) Subset.rfl)
      (inter_subset_inter (cell_sub T (List.suffix_cons ..)) Subset.rfl))
    intro x m
    obtain ⟨u,t⟩ := mem_inter.mp m
    obtain ⟨a,g⟩ := cell_child u
    cases a
    · exact mem_union_left _ (mem_inter.mpr ⟨g,t⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨g,t⟩)
  have f : Disjoint (cell T (false :: v) ∩ S) (cell T (true :: v) ∩ S) :=
    disjoint_left.mpr fun x l r => lt_irrefl x (cell_lt (mem_inter.mp l).1 (mem_inter.mp r).1)
  simp only [pop,e,card_union_of_disjoint f]

theorem pop_event (p : Separated S U) (s : U ⊆ T) (m : 2 ≤ pop T S v) :
    0 < pop T U v := by
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp m
  suffices g : ∀ i ∈ cell T v ∩ S, ∀ j ∈ cell T v ∩ S, i < j → 0 < pop T U v from
    d.lt_or_gt.elim (g i hi j hj) (g j hj i hi)
  intro x l y r h
  obtain ⟨z,k,f,g⟩ := p _ (mem_inter.mp l).2 _ (mem_inter.mp r).2 h
  exact pop_pos.mpr ⟨z,k,cell_between (mem_inter.mp l).1 (mem_inter.mp r).1 (s k) f g⟩

end
end Voronoi.Repetition
