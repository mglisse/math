import Voronoi.Schedules.Letter

/-!
# Projecting a potential cycle to one earlier snapshot
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F : Type} {m i j t : ℕ}
variable {p : Plan A F m}
variable [AddCommGroup A] {u v w : Copy A F} {z : A × F}
variable {ξ : Words A F} {B D : Finset (Copy A F)}

def selected (B : Finset (Copy A F)) (ξ : Words A F) (z : A × F) :=
  (B.filter fun x => word x z ≠ ξ z).image base

def visible (D : Finset (Copy A F)) (ξ : Words A F) (z : A × F) :=
  (D.filter (relevant ξ z)).image base

theorem project_core
    (l : ∀ u ∈ B, Two D (mates p.lift u))
    (r : ∀ v ∈ D, Two B (fun u => mates p.lift u v))
    (a : (D.filter (relevant ξ z)).Nonempty)
    (b : ∀ v ∈ D, relevant ξ z v → present p.visit m (p.last z) (base v)) :
    False := by
  apply (p.trees (p.last z)).leaves (S:=selected B ξ z) (T:=visible D ξ z) (a.image _) z
  · intro x hx
    obtain ⟨u,i,rfl⟩ := mem_image.mp hx
    obtain ⟨m,q⟩ := mem_filter.mp i
    exact (l u m).image (f:=base) (fun v j e =>
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨j,affected e q⟩), project e,b v j (affected e q)⟩)
      fun _ _ _ _ => right_inj
  · intro y hy n
    obtain ⟨v,i,rfl⟩ := mem_image.mp hy
    obtain ⟨m,q⟩ := mem_filter.mp i
    exact (r v m).image (f:=base) (fun u j e =>
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨j,stays e q n⟩),project e,b v m q⟩)
      fun _ _ _ _ => left_inj
  · intro y hy
    obtain ⟨v,i,rfl⟩ := mem_image.mp hy
    obtain ⟨m,q⟩ := mem_filter.mp i
    obtain ⟨u,o,w,j,h,e,f⟩ := r v m
    rcases one_stays e f h q with t|t
    · exact ⟨base u,mem_image_of_mem _ (mem_filter.mpr ⟨o,t⟩),project e,b v m q⟩
    · exact ⟨base w,mem_image_of_mem _ (mem_filter.mpr ⟨j,t⟩),project f,b v m q⟩

end
end Voronoi.Schedules
