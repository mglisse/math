import Voronoi.Light.Tree

/-!
# The total cost of the assigned cells for short and long pairs
-/

namespace Voronoi.Light

open Finset Heavy Repetition
open scoped Classical
noncomputable section

variable {γ ι α β : Type} [Fintype γ] [PartialOrder γ]
variable {p a w u v s : γ} {i j h k : ℕ} {A : Finset γ} {τ : Forest γ}

/-- For each coarse cell use the given nodes at the marks in that cell. -/
def given (I : Finset ι) (w : ι → γ) (a : ι → γ) (v : γ) :=
  (I.filter fun i => w i = v).image a

/-- Each coarse cell buys one group for all the marks there. -/
theorem group (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (I : Finset ι) (w a p : ι → γ) (up : ∀ i ∈ I, a i ≤ w i) (lo : ∀ i ∈ I, w i ≤ p i) :
    ∃ r : γ → Bool × γ, (∀ v ∈ I.image w, Useful (given I w a v) v (r v)) ∧
       ∀ i ∈ I, r (w i) ∈ choices τ h (a i) (p i) := by
  have some (v : γ) : ∃ t, v ∈ I.image w → Useful (given I w a v) v t ∧
      ∀ y ∈ given I w a v, ∀ z, v ≤ z → t ∈ choices τ h y z := by
    by_cases m : v ∈ I.image w
    · have n : (given I w a v).Nonempty := by
        obtain ⟨i,u,q⟩ := mem_image.mp m
        exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨u,q⟩)⟩
      have l : ∀ y ∈ given I w a v, y ≤ v := by
        intro u h
        obtain ⟨i,q,rfl⟩ := mem_image.mp h
        obtain ⟨hi,e⟩ := mem_filter.mp q
        exact (up i hi).trans_eq e
      obtain ⟨r,z⟩ := assignment τ size n l
      exact ⟨r,fun _ => z⟩
    exact ⟨(false,v),fun t => (m t).elim⟩
  choose r z using some
  refine ⟨r,fun v m => (z v m).1,fun i m => ?_⟩
  exact (z _ (mem_image_of_mem w m)).2 _
    (mem_image_of_mem a (mem_filter.mpr ⟨m,rfl⟩)) _ (lo _ m)

/-- The short key can include a radius band as well as a pair.
No charge for each possible coarse level is needed. -/
theorem short_keys (τ : Forest γ) (h : ℕ) (I : Finset ι) (f : ι → α)
    (a p : α → γ) (g : ι → Bool × γ)
    (known : ∀ i ∈ I, g i ∈ choices τ h (a (f i)) (p (f i))) :
    (I.image fun i => (f i,g i)).card ≤ (I.image f).card * (bits h + 2) := by
  let L := fun x => (choices τ h (a x) (p x)).image (x,·)
  have bd (x) : (L x).card ≤ bits h + 2 := card_image_le.trans (choices_size ..)
  have s : (I.image fun i => (f i,g i)) ⊆ (I.image f).biUnion L := by
    intro x m
    obtain ⟨i,l,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ l,mem_image_of_mem _ (known _ l)⟩
  exact (card_le_card s).trans (card_biUnion_le.trans
    ((sum_le_sum (s:=I.image f) (fun x _ => bd x)).trans_eq (by simp)))

omit [Fintype γ] [PartialOrder γ] in
theorem long_keys (I : Finset ι) (u : ι → β) (w : ι → γ) (r : γ → Bool × γ) :
    (I.image fun i => (u i,r (w i))).card ≤ (I.image fun i => (u i,w i)).card := by
  have h := card_image_le (s:=I.image fun i => (u i,w i)) (f:=fun a => (a.1,r a.2))
  rwa [image_image] at h

end
end Voronoi.Light
