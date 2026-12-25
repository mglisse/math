import Voronoi.SpotGrid.Scale

/-!
# The induced grid retains separation at the first level
-/

namespace Voronoi.SpotGrid

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space FourthGrid
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}

def grid (f : Anchors.Grid S) (a : s < 4) : Anchors.Grid (S.image point) where
  scale := radius f s
  pos := positive f s
  step := step f s
  point t x := point (f.point (Spots.layer 4 s t) (point.symm x))
  first x := by rw [Spots.layer,f.first,Equiv.apply_symm_apply]
  sub := by
    intro t x m
    obtain ⟨y,h,rfl⟩ := mem_image.mp m
    rw [Equiv.symm_apply_apply]
    exact mem_image_of_mem point (f.sub _ y h)
  near := by
    intro t x m
    obtain ⟨y,h,rfl⟩ := mem_image.mp m
    cases t with
    | zero =>
      rw [Spots.layer,f.first,Equiv.symm_apply_apply,dist_self]
      exact mul_nonneg (by norm_num) (positive ..).le
    | succ t =>
      rw [radius]
      have r := pos (f.pos (Spots.layer 4 s (t+1)))
      rw [Equiv.symm_apply_apply,le dist_nonneg (by positivity),fourth,mul_pow,power (f.pos _).le]
      linarith only [f.near (Spots.layer 4 s (t+1)) y h,f.pos (Spots.layer 4 s (t+1))]
  apart := by
    intro t x m y n d
    obtain ⟨x,u,rfl⟩ := mem_image.mp m
    obtain ⟨y,v,rfl⟩ := mem_image.mp n
    simp only [Equiv.symm_apply_apply] at d ⊢
    apply (cap f a t).trans
    rw [le (pos (f.pos _)).le dist_nonneg,power (f.pos _).le,fourth]
    exact f.apart _ x u y v (fun z => d (congrArg point z))
  next t _ _ h := congrArg point (f.coarser (Spots.layer_step a t).1 (point.injective h))

end
end Voronoi.SpotGrid
