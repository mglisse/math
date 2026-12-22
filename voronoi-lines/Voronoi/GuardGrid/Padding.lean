import Voronoi.GuardGrid.Setup

/-!
# Choosing one nested grid for each point
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}
variable {g : ι → ι} {w : E → ℕ}
variable {κ : Type} {T : Finset κ} {a₀ : κ → ι}

/-- The palette depends only on the packing constant of the space. -/
theorem pad (pack : Packing E 8 D) (M : Finset ι) (P : ι → E) (d : ι → ℝ)
    (pos : ∀ i ∈ M, 0 < d i) :
    ∃ (F : ℕ → Grid (M.image P)) (u : ι → ℕ), (∀ i ∈ M, u i < D*2+1) ∧
      ∀ c, ∀ U ⊆ M, (∀ i ∈ U, u i = c) → Padded (F c) U P d := by
  let A := M.image P
  obtain ⟨F,z⟩ := grids pack A
  have one (i) (m : i ∈ M) : ∃ c < D*2+1,
      ∀ j ∈ M, dist (P i) (P j) ≤ 2*d i →
        ∀ t, 512*d i < (F c).scale t → (F c).point t (P i) = (F c).point t (P j) := by
    let T := A.filter (fun y => dist (P i) y ≤ 2*d i)
    have h : P i ∈ T := mem_filter.mpr ⟨mem_image_of_mem _ m,by
      rw [dist_self]; linarith only [pos i m]⟩
    have low (j) (l : j ∈ M) (d : dist (P i) (P j) ≤ 2*d i) : P j ∈ T :=
      mem_filter.mpr ⟨mem_image_of_mem _ l,d⟩
    have size : width T ≤ 4*d i := by
      apply width_le (by linarith only [pos _ m])
      intro x hx y hy
      linarith only [dist_triangle_left x y (P i),(mem_filter.mp hx).2,(mem_filter.mp hy).2]
    rcases lt_or_ge 0 (width T) with v|v
    · obtain ⟨c,u,p⟩ := z T (filter_subset _ _) _ v rfl
      refine ⟨c,u,?_⟩
      intro j l y t g
      obtain ⟨_,lt,s⟩ := (F c).single p (by linarith only [size,g] : 128*width T < (F c).scale t)
      exact (F c).coarser lt.le (s _ h _ (low _ l y))
    refine ⟨0,Nat.succ_pos _,?_⟩
    intro j l y t _
    rw [dist_le_zero.mp ((dist_le h (low j l y)).trans v)]
  choose! u a p using one
  exact ⟨F,u,a,fun _ _ sub eq i h j m => eq i h ▸ p i (sub h) j (sub m)⟩

end
end Voronoi.GuardGrid
