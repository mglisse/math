import Voronoi.Origins.Sites

/-!
# The branch and edge alternatives after selecting a group
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]

/-- A useful group gives one of the two kinds of common origin.
In the edge case the marks certifying both inequalities stay
in the group because the entire coarse cell has been assigned. -/
theorem whole (x : γ → Bool × γ)
    (u : ∀ v ∈ I.image p, Light.Useful (Light.given I p r v) v (x v))
    (z : Bool × γ) : Zone (cl I (x ∘ p) z) p r z.2 := by
  let J := cl I (x ∘ p) z
  have f (i) (m : i ∈ J) : Light.Useful (Light.given I p r (p i)) (p i) z := by
    obtain ⟨l,h⟩ := mem_cl.mp m
    rw [← h]
    exact u _ (mem_image_of_mem p l)
  have pick (i) (m : i ∈ J) (b) (l : b ∈ Light.given I p r (p i)) :
      ∃ j ∈ J, p j = p i ∧ r j = b := by
    obtain ⟨j,t,rfl⟩ := mem_image.mp l
    obtain ⟨a,y⟩ := mem_filter.mp t
    exact ⟨j,mem_cl.mpr ⟨a,(congrArg x y).trans (mem_cl.mp m).2⟩,y,rfl⟩
  by_cases b : z.1 = true
  · right
    intro i m
    have d := f i m
    rw [Light.Useful,if_pos b] at d
    obtain ⟨a,⟨l,w,h⟩,⟨k,y,t⟩⟩ := d
    obtain ⟨j,n,e,rfl⟩ := pick _ m _ w
    obtain ⟨v,q,c,rfl⟩ := pick _ m _ y
    exact ⟨a,⟨j,n,e,h⟩,v,q,c,t⟩
  left
  intro i m
  have d := f i m
  rw [Light.Useful,if_neg b] at d
  exact d _ (mem_image_of_mem r (mem_filter.mpr ⟨(mem_cl.mp m).1,rfl⟩))

variable [PartialOrder δ]

theorem Zone.map {x y : ι → δ} {o : δ} (u : Zone J x y o)
    (f : δ → γ) (mono : Monotone f) (a : ∀ i ∈ J, f (x i) = p i)
    (b : ∀ i ∈ J, f (y i) = r i) : Zone J p r (f o) := by
  rcases u with g|g
  · exact .inl fun i m => (b _ m).symm.trans_le (mono (g _ m))
  right
  intro i m
  obtain ⟨s,⟨j,n,l,h⟩,⟨k,v,w,d⟩⟩ := g i m
  have e (j) (n : j ∈ J) (z : x j = x i) :=
    (a _ n).symm.trans ((congrArg f z).trans (a _ m))
  exact ⟨(mono s).trans_eq (a _ m),⟨j,n,e _ n l,(b _ n).symm.trans_le (mono h)⟩,
    k,v,e _ v w,(mono d).trans_eq (b _ v)⟩

end
end Voronoi.Origins
