import Voronoi.TallBlocks.Arc
import Voronoi.Exponent.TallGraph

/-!
# Choosing axes for one common order
-/

namespace Voronoi.TallBlocks

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}

open Set Local Log Log.Distant
variable {s : Scale E} {O T P U Q R W : E} {g : Frame E} {σ μ : ℝ} {a : ℕ → ℝ}

theorem distant (φ : Site E → Site E) (budget : Uniform K μ σ n a) (seed : Frame E)
    (normal : 1/K ≤ ‖Q-R‖) (perp : inner ℝ (Q-R) U = 0)
    (low : 1/K ≤ ‖U‖) (high : ‖U‖ ≤ K) (size : ‖W‖ ≤ K)
    (many : Log.defects q D < n)
    (data :
      BipartiteWins s O U W (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m n σ a ∧
      Base s O (φ ∘ G.A) Q P (Frame.direction (Q-R)) K μ ∧
      Base s O (φ ∘ G.B) R T (Frame.direction (Q-R)) K μ ∧
      CutBound s (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m D) :
    SixEdges.Blocks G := by
  obtain ⟨r,ξ,δ,η,ε,d,b⟩ := budget
  have pq := b.list.pc.trans_le normal
  have pu := b.list.pc.trans_le low
  have p : inner ℝ (Frame.direction (Q-R)) (Frame.direction U) = 0 := by
    rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
      perp,mul_zero,mul_zero]
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes (Frame.dir_unit pq) (Frame.dir_unit pu) p 0
  have dir : U = ‖U‖ • g.T := by rw [gt,← Frame.dir_eq pu]
  have axis : Q-R = ‖Q-R‖ • g.N := by rw [gn,← Frame.dir_eq pq]
  obtain ⟨wins,left,right,cuts⟩ := data
  rw [← gn] at left right
  exact TallBlocks.arc φ ⟨_,_,_,_,_,_,b⟩ wins left right normal axis low high size dir cuts many

end
end Voronoi.TallBlocks
