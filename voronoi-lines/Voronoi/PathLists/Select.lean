import Voronoi.PathLists.Budget

/-!
# Selecting one occurrence at each occupied time of a pair
-/

namespace Voronoi.PathLists

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches CellLists Timeline
open scoped Classical
noncomputable section

variable {E α ι κ ν : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable {I J : Finset ι} {e : ι → α × α} {p q r : ι → Node f} {t : ι → ν}
variable {w w' : Node f → ℕ} {u : κ → Node f} {v : ν → κ}
variable {B : α × α → Finset ν} {ρ : α × α → ν → κ} {a : α × α → ν → Node f}
variable {H : α × α → Node f → Node f → Prop}
variable {b n C D K L h m N F : ℕ} {R : ℝ}

structure Uses (I : Finset ι) (p q r : ι → Node f) (e : ι → α × α)
    (H : α × α → Node f → Node f → Prop) : Prop where
  left : ∀ i ∈ I, p i ≤ r i
  right : ∀ i ∈ I, r i ≤ q i
  read : ∀ i ∈ I, H (e i) (p i) (r i)

theorem Uses.sub (z : Uses I p q r e H) (s : J ⊆ I) : Uses J p q r e H :=
  ⟨fun _ m => z.left _ (s m),fun _ m => z.right _ (s m),fun _ m => z.read _ (s m)⟩

theorem select [LinearOrder ν] [Nonempty ι] (z : Uses I p q r e H)
    (apart : Apart I (w ∘ p) (w ∘ q) e)
    (cl : Clock I (w ∘ q) t) (v₀ : ∀ i ∈ I, u (v (t i)) = q i)
    (seen : ∀ i ∈ I, ∃ d, u d = r i) [Nonempty κ] :
    ∃ ρ a, Gaps w u v ρ a (entries I e t) H := by
  choose! s m l b using (fun a i (h : i ∈ entries I e t a) => mem_entries.mp h)
  choose! d g using seen
  have eq (a i) (h : i ∈ entries I e t a) :
      u (v i) = q (s a i) := by
    have r := v₀ _ (m a i h)
    rwa [b a i h] at r
  refine ⟨fun a i => d (s a i),fun a i => p (s a i),?_,?_,?_,?_⟩
  · intro a i h
    have r := z.read _ (m a i h)
    rw [l a i h] at r
    rwa [g _ (m a i h)]
  · intro a i h
    rw [g _ (m a i h)]
    exact z.left _ (m a i h)
  · intro a i h
    rw [eq _ _ h,g _ (m a i h)]
    exact z.right _ (m a i h)
  intro a i h j k lt
  rw [eq _ _ h]
  apply apart _ (m _ _ h) _ (m _ _ k) ((l _ _ h).trans (l _ _ k).symm)
  exact (cl.lt (m _ _ h) (m _ _ k)).mp (by rwa [b _ _ h,b _ _ k])

end
end Voronoi.PathLists
