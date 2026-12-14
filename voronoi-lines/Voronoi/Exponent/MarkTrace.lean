import Voronoi.Exponent.TraceCopies

/-!
# One copy of each actual supported pair on every mark path

Take the smaller label first. Build the sets of copies as images of
the corresponding sets of marks. The prefix property of the tree
supplies all ancestor relations required for recovery.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ν κ : Type*} [LinearOrder α] [DecidableEq ν] {M : Finset (Finset α)}
variable {S V : Finset α} {e : α × α} {B R h r q L k : ℕ}

def two (S : Finset α) := (S ×ˢ S).filter fun e => e.1 < e.2
def support (M : Finset (Finset α)) := M.biUnion two
def occurrences (M : Finset (Finset α)) (e : α × α) := M.filter fun S => e ∈ two S

theorem mem_two : e ∈ two S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  simp [two,and_assoc]

theorem mem_occurrences : S ∈ occurrences M e ↔ S ∈ M ∧ e ∈ two S := mem_filter

theorem support_mono {M' : Finset (Finset α)} (h : M ⊆ M') : support M ⊆ support M' :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem support_bound (inV : ∀ S ∈ M, S ⊆ V) : (support M).card ≤ V.card^2 := by
  have sub : support M ⊆ V ×ˢ V := by
    intro e he
    obtain ⟨S,hs,t⟩ := mem_biUnion.mp he
    obtain ⟨a,b,_⟩ := mem_two.mp t
    exact mem_product.mpr ⟨inV _ hs a,inV _ hs b⟩
  exact (card_le_card sub).trans_eq (by rw [card_product,pow_two])

abbrev Tree (α ν : Type*) := Traces (Finset α) ν

/-- All occupied occurrences have a stopping node in this common
tree. At each node the graph of stopped pairs has a class for each
edge and the usual local graph budget. -/
structure Plan (V : Finset α) (M : Finset (Finset α)) (T : Tree α ν)
    (κ : Type*) (k q L B R h r : ℕ) where
  stop : α × α → Finset α → ℕ
  paid : α × α → ℕ → Finset α → Prop
  G : (ℕ × ν) → κ → α → α → Prop
  available : (ℕ × ν) → α → Finset κ
  marks : ∀ S ∈ M, S ⊆ V ∧ S.card = k+2
  branches : ∀ e ∈ support M, Branches T (occurrences M e) (stop e) (paid e) B R
  depth : ∀ S ∈ M, ∀ e ∈ two S, stop e S ≤ h
  budget : ∀ S ∈ M, ∀ e ∈ two S, Step.remaining (paid e) (stop e) 0 S ≤ r
  listed : ∀ S ∈ M, ∀ e ∈ two S, ∃ c, G (T.atDepth (stop e S) S) c e.1 e.2
  classes : Classes V G available q L

namespace Plan

variable {T : Tree α ν} (p : Plan V M T κ k q L B R h r)

/-- Locations of all copies of the given pair. -/
def copies (e : α × α) := (occurrences M e).image (T.located (p.stop e) e)

/-- Locations of the pairs of a single mark. -/
def onPath (S : Finset α) := (two S).image fun e => T.located (p.stop e) e S

theorem replicate (pos : 0 < B) (e : α × α) (he : e ∈ support M) :
    Storage.Replicates B R h (r+1) (p.copies e) := by
  apply (p.branches e he).root pos
  · intro S hs
    obtain ⟨a,b⟩ := mem_occurrences.mp hs
    exact p.depth S a e b
  · intro S hs
    obtain ⟨a,b⟩ := mem_occurrences.mp hs
    exact p.budget S a e b

theorem subset (hs : S ∈ M) : p.onPath S ⊆ (support M).biUnion p.copies := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨e,mem_biUnion.mpr ⟨S,hs,he⟩,
    mem_image_of_mem _ (mem_occurrences.mpr ⟨hs,he⟩)⟩

theorem cover (S : Finset α) : Storage.Covers (p.onPath S) S := by
  intro x hx y hy ne
  rcases ne.lt_or_gt with a|a
  · have h : (x,y) ∈ two S := mem_two.mpr ⟨hx,hy,a⟩
    exact ⟨_,mem_image_of_mem _ h,.inl ⟨rfl,rfl⟩⟩
  · have h : (y,x) ∈ two S := mem_two.mpr ⟨hy,hx,a⟩
    exact ⟨_,mem_image_of_mem _ h,.inr ⟨rfl,rfl⟩⟩

theorem stored (hs : S ∈ M) : Stored V p.G (T.ancestors M h) Prod.fst (p.onPath S) S := by
  refine ⟨(p.marks S hs).1,p.cover S,?_,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,c⟩ := mem_two.mp he
    exact ⟨a,b,c.ne,p.listed S hs e he⟩
  · intro x hx y hy le
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    exact T.ancestor hs le (p.depth S hs f hf)

end Plan

end Voronoi.Exponent.Count
