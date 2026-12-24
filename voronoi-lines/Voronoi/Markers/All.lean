import Voronoi.Markers.Choose

/-!
# A simultaneous list for all the groups
-/

namespace Voronoi.Markers

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} {T U : Finset ι} {r : ι → ℤ} {l : ι → ℝ} {a b : ι} {s : ℤ}

structure ListOn (T : Finset ι) (key : ι → κ) (r : ι → ℤ) (l : ι → ℝ)
    (U : Finset ι) : Prop where
  sub : U ⊆ T
  cost : U.card ≤ (T.image key).card*3
  up : ∀ a ∈ T, ∃ b ∈ U, key b = key a ∧ (∀ c ∈ T, key c = key a → r c ≤ r b) ∧
    (r a = r b → l a ≤ l b)
  down : ∀ a ∈ T, ∀ s < r a, (∀ c ∈ T, key c = key a → s ≤ r c) →
    ∃ b ∈ U, key b = key a ∧ s < r b ∧ r b ≤ r a ∧ (r a = r b → l b ≤ l a)

theorem choose (T : Finset ι) (key : ι → κ) (r : ι → ℤ) (l : ι → ℝ) :
    ∃ U, ListOn T key r l U := by
  let W := fun k => T.filter fun a => key a = k
  choose v h using fun k => pick (W k) r l
  let G := T.image key
  let U := G.biUnion v
  have self (a) (d : a ∈ T) : a ∈ W (key a) := mem_filter.mpr ⟨d,rfl⟩
  have sub (a) (d : a ∈ T) : v (key a) ⊆ U :=
    fun _ e => mem_biUnion.mpr ⟨_,mem_image_of_mem key d,e⟩
  refine ⟨U,?_,?_,?_,?_⟩
  · intro a d
    obtain ⟨k,_,e⟩ := mem_biUnion.mp d
    exact (mem_filter.mp ((h k).sub e)).1
  · refine card_biUnion_le.trans ?_
    have e := sum_le_sum (s:=G) fun k _ => (h k).cost
    rwa [sum_const,smul_eq_mul] at e
  · intro a d
    obtain ⟨b,e,g,t⟩ := (h _).up _ (self a d)
    exact ⟨b,sub _ d e,(mem_filter.mp ((h _).sub e)).2,
      fun c u j => g _ (mem_filter.mpr ⟨u,j⟩),t⟩
  intro a d s p q
  obtain ⟨b,e,g⟩ := (h _).down _ (self a d) _ p fun c t =>
    q _ (mem_filter.mp t).1 (mem_filter.mp t).2
  exact ⟨b,sub _ d e,(mem_filter.mp ((h _).sub e)).2,g⟩

end
end Voronoi.Markers
