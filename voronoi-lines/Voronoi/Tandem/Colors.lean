import Voronoi.Crown.Point
import Voronoi.Ribbon.Spatial

/-!
# Coloring fibers independently
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

def Draw (F : Type) [MetricSpace F] (b : ℕ) (J : ℝ) (L m : ℕ) (S : Sample R3 χ) :=
  Cover (fun Y => Overlay.Realizes Y.M (Guard.band Y) F b J L) m S

def part (S : Sample R3 χ) (u : Finset S.label → E) (x : E) :=
  S.within (S.M.filter fun j => u j = x) (filter_subset _ _)

variable [MetricSpace F]

theorem colors (d : ∀ i ∈ S.M, Draw F b J L m (S.piece u i)) :
    ∃ c : Finset S.label → ℕ, (∀ i ∈ S.M, c i < m) ∧
      ∀ I ⊆ S.M, (∀ i ∈ I, ∀ j ∈ I, c i = c j) → ∀ i ∈ I,
        Overlay.Realizes (Overlay.fiber I u i) (Guard.band S) F b J L := by
  have t (x : E) (h : x ∈ S.M.image u) : Draw F b J L m (part S u x) := by
    obtain ⟨i,r,rfl⟩ := mem_image.mp h
    exact d i r
  unfold Draw Cover at t
  choose! v a p using t
  let c := fun i => v (u i) i
  refine ⟨c,fun i h => a _ (mem_image_of_mem _ h) i (mem_filter.mpr ⟨h,rfl⟩),?_⟩
  intro I s col i h
  let A := Overlay.fiber I u i
  have sub : A ⊆ (part S u (u i)).M := by
    intro j n
    obtain ⟨g,w⟩ := mem_filter.mp n
    exact mem_filter.mpr ⟨s g,w⟩
  have ne : A.Nonempty := ⟨i,mem_filter.mpr ⟨h,rfl⟩⟩
  apply p _ (mem_image_of_mem _ (s h)) A sub ne
  intro j l k r
  obtain ⟨s₁,w₁⟩ := mem_filter.mp l
  obtain ⟨s₂,w₂⟩ := mem_filter.mp r
  have eq := col _ s₁ _ s₂
  unfold c at eq
  rwa [w₁,w₂] at eq

end
end Voronoi.Tandem
