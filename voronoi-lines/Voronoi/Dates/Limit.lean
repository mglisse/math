import Voronoi.Dates.Annuli

/-!
# Converting an ordered test into a spatial test with one extra annulus
-/

namespace Voronoi.Dates

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [LinearOrder α]
variable {M : Finset (Finset α)} {H : Finset (α × α)}
variable {r : Finset α → ℕ} {s : Finset α → β}
variable {i j k t u n m b D : ℕ} {A : Annuli (b+1) 3}

theorem test (lim : Limit univ (contract r (occurrences M)) b D) :
    Overlay.Test M (day ∘ r) (b+1) 3 D := by
  intro i _ A H h
  have v (p) (e : ↥H) := (h _ e.property).2 p
  choose x mem hit using v
  apply lim H (subset_univ _)
  refine ⟨fun p e => r (x p.succ e),fun p e => mem_image_of_mem r (mem p.succ e),?_⟩
  intro p q e u v
  exact ordered (A:=A) (i:=r i) (k:=r (x 0 u)) (hit 0 u) e (hit p.succ u) (hit q.succ v)

theorem realize (same : ∀ i ∈ M, ∀ j ∈ M, r i = r j → s i = s j)
    (lim : Limit univ (contract r (occurrences M)) b D) :
    Overlay.Realizes M s ℝ (b+1) 3 D :=
  ⟨day ∘ r,test lim,fun i m j n e => same i m j n (mono.injective e)⟩

end
end Voronoi.Dates
