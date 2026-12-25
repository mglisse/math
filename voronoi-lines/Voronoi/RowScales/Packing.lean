import Voronoi.RowScales.Heights

/-!
# Packing nodes close at an externally chosen scale
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem location (O : E) (A : Node f) : dist A.location (O,(0:ℝ)) = size O A := by
  simp only [size,Node.location,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos A.pos]

theorem raised (u : size O A ≤ 64*K*f.scale t) :
    dist (Node.up t A).location (O,(0:ℝ)) ≤ (64*K+2)*f.scale t := by
  rw [← location] at u
  have v : dist (Node.up t A).location A.location ≤ 2*f.scale t := Node.up_near t A
  linarith only [v,u,dist_triangle (Node.up t A).location A.location (O,(0:ℝ))]

theorem packed {y : Fin m → Node f}
    (pack : Packing (E × ℝ) (64*K+2) D)
    (u : ∀ i ∈ T, size O (y i) ≤ 64*K*f.scale t) :
    (T.image (fun i => Node.up t (y i))).card ≤ D*2 := by
  rw [← card_image_of_injective _ Node.inj]
  apply Anchors.Separate.local_count _ pack (f.pos _) (O,0) Subset.rfl
  · intro x hx
    obtain ⟨z,m,rfl⟩ := mem_image.mp hx
    obtain ⟨i,e,rfl⟩ := mem_image.mp m
    exact raised (u i e)
  intro x hx z hz v
  obtain ⟨x,lx,rfl⟩ := mem_image.mp hx
  obtain ⟨z,lz,rfl⟩ := mem_image.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp lx
  obtain ⟨j,_,rfl⟩ := mem_image.mp lz
  exact Node.up_apart (fun e => v (congrArg Node.location e))

end
end Voronoi.RowScales
