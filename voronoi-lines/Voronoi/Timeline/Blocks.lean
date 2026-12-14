import Voronoi.Timeline.Basic

/-!
# Consecutive blocks and price events
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

/-- A monotone map groups successive times. Empty blocks are allowed. -/
structure Blocks (T : Finset ι) (U : Finset κ) (z : ι → κ) : Prop where
  cover : ∀ i ∈ T, z i ∈ U
  sorted : MonotoneOn z (↑T : Set ι)

def part (z : ι → κ) (j : κ) (s : Finset ι) := s.filter (z · = j)

def withinBlock (z : ι → κ) (j : κ) (A : β → Finset ι) := fun x => part z j (A x)

def contract (z : ι → κ) (A : β → Finset ι) := fun e => (A e).image z

section
omit [LinearOrder ι]

theorem mem_part {i : ι} {j : κ} {s : Finset ι} :
    i ∈ part z j s ↔ i ∈ s ∧ z i = j := mem_filter

theorem part_sub (z : ι → κ) (j : κ) (s : Finset ι) : part z j s ⊆ s :=
  filter_subset _ _

theorem part_mono (z : ι → κ) (j : κ) {r s : Finset ι} (h : r ⊆ s) :
    part z j r ⊆ part z j s :=
  filter_subset_filter _ h

end

theorem Blocks.less (g : Blocks T U z) {i j : ι} (a : i ∈ T) (b : j ∈ T)
    (lt : z i < z j) : i < j :=
  lt_of_not_ge fun f => lt.not_ge (g.sorted b a f)

theorem Blocks.image (g : Blocks T U z) {s : Finset ι} (a : s ⊆ T) :
    s.image z ⊆ U :=
  image_subset_iff.mpr fun i m => g.cover i (a m)

theorem Blocks.sum (g : Blocks T U z) {s : Finset ι} (a : s ⊆ T) :
    ∑ j ∈ U, (part z j s).card = s.card := by
  simpa only [part,sum_const_nat, Nat.mul_one] using
    sum_fiberwise_of_maps_to (s:=s) (t:=U) (g:=z) (fun i m => g.cover i (a m))
      (fun _ => (1:ℕ))

omit [Fintype α] in
theorem Blocks.mass (g : Blocks T U z) (a : Inside E A T) :
    ∑ j ∈ U, mass E (withinBlock z j A) = mass E A := by
  simp only [Timeline.mass,withinBlock]
  rw [sum_comm]
  exact sum_congr rfl fun e h => g.sum (a e h)

theorem Blocks.weight (g : Blocks T U z) (a : Valid P T) :
    ∑ j ∈ U, weight (withinBlock z j P) = weight P := by
  simp only [Timeline.weight,withinBlock]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => g.sum (a x)

theorem Separated.in_block {s p : Finset ι} (h : Separated s p)
    (g : Blocks T U z) (a : s ⊆ T) (b : p ⊆ T) (j : κ) :
    Separated (part z j s) (part z j p) := by
  intro i hi k hk d
  obtain ⟨m,e⟩ := mem_part.mp hi
  obtain ⟨n,f⟩ := mem_part.mp hk
  obtain ⟨v,mv,r,l⟩ := h i m k n d
  have x := g.sorted (a m) (b mv) r
  have y := g.sorted (b mv) (a n) l
  exact ⟨v,mem_part.mpr ⟨mv,le_antisymm (y.trans_eq f) (e.symm.trans_le x)⟩,r,l⟩

theorem Separated.contract {s p : Finset ι} (h : Separated s p)
    (g : Blocks T U z) (a : s ⊆ T) (b : p ⊆ T) :
    Separated (s.image z) (p.image z) := by
  intro i hi k hk d
  obtain ⟨x,m,rfl⟩ := mem_image.mp hi
  obtain ⟨y,n,rfl⟩ := mem_image.mp hk
  obtain ⟨v,mv,r,l⟩ := h x m y n (g.less (a m) (a n) d)
  exact ⟨_,mem_image_of_mem _ mv,g.sorted (a m) (b mv) r,g.sorted (b mv) (a n) l⟩

omit [Fintype α] in
theorem Charged.in_block (c : Charged E A P) (g : Blocks T U z)
    (a : Inside E A T) (v : Valid P T) (j : κ) :
    Charged E (withinBlock z j A) (withinBlock z j P) :=
  fun e m => ⟨(c e m).1.in_block g (a e m) (v _) j,(c e m).2.in_block g (a e m) (v _) j⟩

omit [Fintype α] in
theorem Charged.contract (c : Charged E A P) (g : Blocks T U z)
    (a : Inside E A T) (v : Valid P T) :
    Charged E (contract z A) (contract z P) :=
  fun e m => ⟨(c e m).1.contract g (a e m) (v _),(c e m).2.contract g (a e m) (v _)⟩

end
end Voronoi.Timeline
