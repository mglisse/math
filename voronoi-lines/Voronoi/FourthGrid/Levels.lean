import Voronoi.FourthGrid.Packing

/-!
# A dyadic grid with exactly the original cells
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

def net (f : Anchors.Grid S) : Log.NetTree (S.image point) where
  scale t := root (f.scale t)
  pos t := pos (f.pos _)
  double t := by rw [f.step,double (f.pos _)]
  point t x := point (f.point t (point.symm x))
  first x := by rw [f.first,Equiv.apply_symm_apply]
  sub := by
    intro t x m
    obtain ⟨y,h,rfl⟩ := mem_image.mp m
    rw [Equiv.symm_apply_apply]
    exact mem_image_of_mem point (f.sub t y h)
  near := by
    intro t x m
    obtain ⟨y,h,rfl⟩ := mem_image.mp m
    have r := pos (f.pos t)
    rw [Equiv.symm_apply_apply,le dist_nonneg (by positivity),fourth,mul_pow,power (f.pos _).le]
    linarith only [f.near t y h,f.pos t]
  apart := by
    intro t x m y n d
    obtain ⟨x,u,rfl⟩ := mem_image.mp m
    obtain ⟨y,v,rfl⟩ := mem_image.mp n
    simp only [Equiv.symm_apply_apply] at d ⊢
    rw [le (pos (f.pos _)).le dist_nonneg,power (f.pos _).le,fourth]
    exact f.apart t x u y v (fun z => d (congrArg point z))
  next t _ _ h := congrArg point (f.next t _ _ (point.injective h))

end
end Voronoi.FourthGrid
