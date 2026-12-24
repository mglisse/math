import Voronoi.Radix.Assign
import Voronoi.Origins.Zones

/-!
# The witnesses bounding the scale may be outside the group
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}
open Revisits Fine Depot Timeline Tickets Branches Lanes Heavy Origins
variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι}
variable {p r s t : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {g : ι → ν} {a : Trio ι α}
variable [PartialOrder γ]

/-- J is a group in I. In the second case the two witnesses of
the bounds on o may be chosen anywhere in the original cell. -/
def Region (I J : Finset ι) (p r : ι → γ) (o : γ) :=
  (∀ i ∈ J, r i ≤ o) ∨ (∀ i ∈ J, o ≤ p i ∧
    (∃ j ∈ I, p j = p i ∧ r j ≤ o) ∧ (∃ j ∈ I, p j = p i ∧ o ≤ r j))

theorem chosen [Fintype γ] {g : ι → Bool × γ}
    (f : ∀ i ∈ I, Light.Useful (Light.given I p r (p i)) (p i) (g i))
    (z : Bool × γ) : Region I (cl I g z) p r z.2 := by
  have useful (i) (m : i ∈ cl I g z) : Light.Useful (Light.given I p r (p i)) (p i) z := by
    obtain ⟨l,h⟩ := mem_cl.mp m
    rw [← h]
    exact f i l
  have pick (i) (b) (l : b ∈ Light.given I p r (p i)) :
      ∃ j ∈ I, p j = p i ∧ r j = b := by
    obtain ⟨j,t,rfl⟩ := mem_image.mp l
    exact ⟨j,(mem_filter.mp t).1,(mem_filter.mp t).2,rfl⟩
  by_cases b : z.1 = true
  · right
    intro i m
    have d := useful i m
    rw [Light.Useful,if_pos b] at d
    obtain ⟨a,⟨l,w,h⟩,⟨k,y,t⟩⟩ := d
    obtain ⟨j,n,e,rfl⟩ := pick _ _ w
    obtain ⟨v,q,c,rfl⟩ := pick _ _ y
    exact ⟨a,⟨j,n,e,h⟩,v,q,c,t⟩
  left
  intro i m
  have d := useful i m
  rw [Light.Useful,if_neg b] at d
  exact d _ (mem_image_of_mem r (mem_filter.mpr ⟨(mem_cl.mp m).1,rfl⟩))

variable [PartialOrder δ]

theorem Region.map {x y : ι → δ} {o : δ} (u : Region I J x y o)
    (j : J ⊆ I) (f : δ → γ) (mono : Monotone f) (a : ∀ i ∈ I, f (x i) = p i)
    (b : ∀ i ∈ I, f (y i) = r i) : Region I J p r (f o) := by
  rcases u with g|g
  · exact .inl fun i m => (b _ (j m)).symm.trans_le (mono (g _ m))
  right
  intro i m
  obtain ⟨s,⟨l,n,h,v⟩,⟨k,r,w,d⟩⟩ := g i m
  have e (k) (n : k ∈ I) (z : x k = x i) :=
    (a _ n).symm.trans ((congrArg f z).trans (a _ (j m)))
  exact ⟨(mono s).trans_eq (a _ (j m)),⟨l,n,e _ n h,(b _ n).symm.trans_le (mono v)⟩,
    k,r,e _ r w,(mono d).trans_eq (b _ r)⟩

end
end Voronoi.Radix
