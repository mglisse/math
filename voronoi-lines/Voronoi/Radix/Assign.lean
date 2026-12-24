import Voronoi.Radix.Nodes
import Voronoi.Light.Groups

/-!
# The groups and the two separate bounds
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}
open Heavy
variable {γ ι : Type} [Fintype γ] [PartialOrder γ]
variable {p a w u v s : γ} {A : Finset γ} {τ : Forest γ}

/-- A cell has a list, each short key has a list, and each
observation can use a group in both lists. -/
theorem assign (τ : Forest γ) (sz : Fintype.card γ ≤ 2^(h+2))
    (I : Finset ι) (w a p : ι → γ) (up : ∀ i ∈ I, a i ≤ w i) (lo : ∀ i ∈ I, w i ≤ p i) :
    ∃ (L : γ → Finset (Bool × γ)) (g : ι → Bool × γ),
      (∀ v, (L v).card ≤ base h) ∧
      ∀ i ∈ I, g i ∈ L (w i) ∧ Light.Useful (Light.given I w a (w i)) (w i) (g i) ∧
        g i ∈ offers τ h (a i) (p i) := by
  have some (v : γ) :
      ∃ L, L.card ≤ base h ∧ Suitable τ h (Light.given I w a v) v L := by
    rcases (Light.given I w a v).eq_empty_or_nonempty with z|n
    · exact ⟨∅,by simp,fun _ m => by simp [z] at m⟩
    refine menus τ sz n ?_
    intro u m
    obtain ⟨i,q,rfl⟩ := mem_image.mp m
    obtain ⟨l,e⟩ := mem_filter.mp q
    exact (up i l).trans_eq e
  choose L b t using some
  have pick (i : ι) : ∃ z, i ∈ I → z ∈ L (w i) ∧
      Light.Useful (Light.given I w a (w i)) (w i) z ∧ z ∈ offers τ h (a i) (p i) := by
    by_cases v : i ∈ I
    · obtain ⟨z,l⟩ := t (w i) (a i) (mem_image_of_mem a (mem_filter.mpr ⟨v,rfl⟩)) _ (lo i v)
      exact ⟨z,fun _ => l⟩
    exact ⟨(false,w i),fun k => (v k).elim⟩
  choose g good using pick
  exact ⟨L,g,b,good⟩

end
end Voronoi.Radix
