import Voronoi.Horizon.Order

/-!
# Packing the ancestors of nodes close to a given point
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem close (h : 1 ≤ H) (k : 1 ≤ K) (l : dist A.center O ≤ H*A.radius)
    (u : A.radius ≤ K * f.scale t) :
    dist (Node.up t A).location (O,(0:ℝ)) ≤ (H*K+2) * f.scale t := by
  have high := Node.up_near t A
  rw [Node.dist_nodes,max_le_iff] at high
  have v := le_trans (le_abs_self _) high.2
  have p := mul_le_mul_of_nonneg_left u (zero_le_one.trans h)
  have g := mul_le_mul_of_nonneg_right h (mul_nonneg (zero_le_one.trans k) (f.pos t).le)
  rw [Node.location,Prod.dist_eq,Real.dist_eq]
  dsimp only
  rw [sub_zero,abs_of_pos (Node.up t A).pos,max_le_iff]
  constructor
  · linarith only [dist_triangle (Node.up t A).center A.center O,high.1,l,p]
  linarith only [v,u,g]

theorem packed {y : Fin m → Node f} (h : 1 ≤ H) (k : 1 ≤ K)
    (pack : Packing (E × ℝ) (H*K+2) D)
    (l : ∀ i ∈ T, dist (y i).center O ≤ H*(y i).radius)
    (u : ∀ i ∈ T, (y i).radius ≤ K * f.scale t) :
    (T.image (fun i => Node.up t (y i))).card ≤ D*2 := by
  rw [← card_image_of_injective _ Node.inj]
  apply Anchors.Separate.local_count _ pack (f.pos _) (O,0) Subset.rfl
  · intro x hx
    obtain ⟨z,m,rfl⟩ := mem_image.mp hx
    obtain ⟨i,e,rfl⟩ := mem_image.mp m
    exact close h k (l i e) (u i e)
  intro x hx z hz v
  obtain ⟨x,lx,rfl⟩ := mem_image.mp hx
  obtain ⟨z,lz,rfl⟩ := mem_image.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp lx
  obtain ⟨j,_,rfl⟩ := mem_image.mp lz
  exact Node.up_apart (fun e => v (congrArg Node.location e))

end
end Voronoi.Strips
