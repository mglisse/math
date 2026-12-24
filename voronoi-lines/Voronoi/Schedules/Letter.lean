import Voronoi.Schedules.Matching
import Mathlib.Data.Finset.Max

/-!
# The first relevant letter on a branch
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F : Type} {m i j t : ℕ}
variable {p : Plan A F m}
variable [AddCommGroup A] {u v w : Copy A F} {z : A × F}
variable {ξ : Words A F} {B D : Finset (Copy A F)}

def relevant (ξ : Words A F) (z : A × F) (v : Copy A F) :=
  base v = z ∨ word v z ≠ ξ z

theorem affected (a : mates p.lift u v) (q : word u z ≠ ξ z) : relevant ξ z v := by
  by_cases b : base v = z
  · exact Or.inl b
  · exact Or.inr (fun e => q ((same_elsewhere a (Ne.symm b)).trans e))

theorem stays (a : mates p.lift u v) (b : relevant ξ z v) (n : base v ≠ z) :
    word u z ≠ ξ z := by
  rw [same_elsewhere a (Ne.symm n)]
  exact b.resolve_left n

theorem one_stays (a : mates p.lift u v) (b : mates p.lift w v)
    (n : u ≠ w) (r : relevant ξ z v) : word u z ≠ ξ z ∨ word w z ≠ ξ z := by
  by_cases e : base v = z
  · subst z
    by_cases q : word u (base v) = ξ (base v)
    · exact Or.inr fun s => different a b n (q.trans s.symm)
    · exact Or.inl q
  exact Or.inl (stays a r e)

omit [AddCommGroup A] in
theorem first_letter [Fintype A] [Fintype F] (t : D.Nonempty)
    (g : ∀ v ∈ D, along p ξ v) :
    ∃ z, (D.filter (relevant ξ z)).Nonempty ∧
      ∀ v ∈ D, relevant ξ z v → present p.visit m (p.last z) (base v) := by
  let L := univ.filter (fun z => ∃ v ∈ D, relevant ξ z v)
  obtain ⟨v,a⟩ := t
  have b : base v ∈ L := mem_filter.mpr ⟨mem_univ _,v,a,Or.inl rfl⟩
  obtain ⟨z,l,e⟩ := exists_min_image L p.last ⟨_,b⟩
  obtain ⟨y,i,j⟩ := (mem_filter.mp l).2
  refine ⟨z,⟨y,mem_filter.mpr ⟨i,j⟩⟩,?_⟩
  intro w h r
  refine ⟨?_,e _ (mem_filter.mpr ⟨mem_univ _,w,h,Or.inl rfl⟩)⟩
  change p.first (base w) ≤ p.last z
  rcases r with rfl|u
  · exact p.first_le _
  · exact le_of_not_gt (fun b => u (g w h z b))

end
end Voronoi.Schedules
