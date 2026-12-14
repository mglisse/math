import Voronoi.Timeline.Blocks

/-!
# A partition of the ordered set of times
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

def index (T : Finset ι) (i : ι) := (T.filter (· < i)).card

theorem index_lt {i : ι} (h : i ∈ T) : index T i < T.card :=
  card_lt_card (ssubset_iff_of_subset (filter_subset _ _) |>.mpr
    ⟨i,h,fun g => lt_irrefl i (mem_filter.mp g).2⟩)

theorem index_strict (T : Finset ι) : StrictMonoOn (index T) (↑T : Set ι) := by
  intro i hi j _ ij
  have sub : T.filter (· < i) ⊆ T.filter (· < j) :=
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans ij⟩
  exact card_lt_card (ssubset_iff_of_subset sub |>.mpr
    ⟨i,mem_filter.mpr ⟨hi,ij⟩,fun g => lt_irrefl i (mem_filter.mp g).2⟩)

theorem partition (size : T.card ≤ m * n) (p : 0 < m) :
    ∃ z : ι → ℕ, Blocks T (range n) z ∧ ∀ j ∈ range n, (part z j T).card ≤ m := by
  let z := fun i => index T i / m
  have g : Blocks T (range n) z := by
    refine ⟨fun i hi => mem_range.mpr ?_,?_⟩
    · exact (Nat.div_lt_iff_lt_mul p).mpr ((index_lt hi).trans_le (size.trans_eq (mul_comm _ _)))
    · intro i hi j hj ij
      exact Nat.div_le_div_right ((index_strict T).monotoneOn hi hj ij)
  refine ⟨z,g,fun j _ => ?_⟩
  rw [← card_range m]
  refine card_le_card_of_injOn (fun i => index T i % m)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ p)) ?_
  intro i hi k hk h
  obtain ⟨mi,ei⟩ := mem_part.mp hi
  obtain ⟨mk,ek⟩ := mem_part.mp hk
  have eq : index T i / m = index T k / m := ei.trans ek.symm
  apply (index_strict T).injOn mi mk
  calc
    _ = _ := (Nat.div_add_mod (index T i) m).symm
    _ = _ := by rw [eq,show index T i % m = index T k % m from h,Nat.div_add_mod]

end
end Voronoi.Timeline
