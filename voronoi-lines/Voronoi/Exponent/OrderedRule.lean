import Voronoi.Exponent.Rule
import Voronoi.Exponent.Blocks

/-!
# Ordered trees and common witness blocks

Only a preceding occupied sibling is needed. There is at most one
occupied child without one. At a fixed depth in the history the block
is the whole prefix in the parent that is earlier than the child.
-/

namespace Voronoi.Exponent.Ordered

open Finset
open scoped Classical

variable {α ι : Type*} [LinearOrder α] {S : Finset α} {A : Finset ι}
variable {h B L : ℕ} {p : Hierarchy ι α B L}

def Valid (p : Hierarchy ι α B L) : Prop := ∀ U ⊆ p.S, Sorted (p.split U)

theorem hierarchy (key : ι → α) (mem : ∀ i, key i ∈ S)
    (pb : 0 < B) (large : 2*L ≤ B) :
    ∃ p : Hierarchy ι α B L, p.S = S ∧ p.key = key ∧ Valid p := by
  choose split d s using fun U : Finset α => division U pb large
  exact ⟨⟨S,key,mem,split,fun U _ => d U⟩,rfl,rfl,fun U _ => s U⟩

noncomputable def earlierBlock (U V : Finset α) :=
  U.filter fun x => ∀ y ∈ V, x < y

def Prior (p : Hierarchy ι α B L) (A : Finset ι) (U V : Finset α) :=
  ∃ i ∈ A, p.key i ∈ earlierBlock U V

noncomputable def rule (v : Valid p) (A : Finset ι) : Rule p A 1 where
  interior := Prior p A
  ordinary U sub := by
    apply card_le_one.mpr
    intro V hv W hw
    obtain ⟨m,_,⟨x,hx⟩,nv⟩ := mem_filter.mp hv
    obtain ⟨n,_,⟨y,hy⟩,nw⟩ := mem_filter.mp hw
    obtain ⟨⟨i,hi,rfl⟩,xv⟩ := mem_occupied.mp hx
    obtain ⟨⟨j,hj,rfl⟩,yw⟩ := mem_occupied.mp hy
    by_contra ne
    rcases v U sub V m W n ne with a|a
    · exact nw ⟨i,hi,mem_filter.mpr ⟨(p.div _ sub).inside _ m xv,a _ xv⟩⟩
    · exact nv ⟨j,hj,mem_filter.mpr ⟨(p.div _ sub).inside _ n yw,a _ yw⟩⟩

variable {b d : ℕ} {i j : ι}

noncomputable def block (p : Hierarchy ι α B L) (i : ι) (t : ℕ) :=
  earlierBlock (p.node t i) (p.node (t+1) i)

theorem separated {t u : ℕ} (p : Hierarchy ι α B L) (i : ι) (lt : t < u) :
    Before (block p i t) (block p i u) := by
  intro x hx y hy
  exact (mem_filter.mp hx).2 y (p.nested lt i (mem_filter.mp hy).1)

theorem core {t : ℕ} (p : Hierarchy ι α B L) (i : ι) (lt : t < d) :
    Before (block p i t) (p.node d i) := by
  intro x hx y hy
  exact (mem_filter.mp hx).2 y (p.nested lt i hy)

theorem witness (v : Valid p) (height : p.S.card ≤ L^h)
    (stop : (rule v A).stop b h j = d) (same : p.node d i = p.node d j)
    (big : 1 < (p.node d i).card) {t : ℕ} (ht : t ∈ (rule v A).history d i) :
    t < d ∧ ∃ k ∈ A, p.key k ∈ block p i t := by
  subst d
  rw [same] at big
  rw [(rule v A).common same] at ht
  obtain ⟨lt,hit⟩ := ((rule v A).early height big).2 t ht
  rw [block,p.earlier lt.le same,p.earlier lt same]
  exact ⟨lt,hit⟩

end Voronoi.Exponent.Ordered
