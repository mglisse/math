import Voronoi.MixedBlocks.Segment
import Voronoi.Exposure.Parabolic

/-!
# Retaining the order after resolving exceptional contacts
-/

namespace Voronoi.MixedBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Local Height Mixed Log
open scoped Classical
noncomputable section

open Exposure Log.Arc Exposure.Parabolic
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3}
variable {v e e₁ e₂ : R3} {p t w C c η l u J μ σ : ℝ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}
variable {x y : S.label}
variable {L U : Fin (n+1) → ℝ}

theorem transfer (h : Mixed.Precision (r.lower/2) (2*r.upper) J μ σ (2*ξ) b a)
    (seed : Frame R3) (unit : ‖N‖ = 1) (flat : z N v = 0) (uv : ‖v‖ = 1)
    (px : 0 < ξ) (g : Good Y safe) (room : Room Y N v e₁ e₂ x y p H r.lower r.upper ξ δ L U)
    (k : Fin (n+1)) (pl : 0 < L k) (len : 2*L k ≤ U k)
    (data : Slices G N v e₁ e₂ H p r ξ L U)
    (pin : Has G x y)
    (hits : ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges,
      Mixed.Hit (g.move G).A (g.move G).B (G.l e) (G.m e) N v t H (r.lower/2) (2*r.upper) (2*ξ))
    (cuts : Mixed.Cuts R3 q m D) (many : Log.defects q D < b) : SixEdges.Blocks G := by
  have gap : r.lower ≤ offset N H p (S.L x)-offset N H p (S.L y) := by
    obtain ⟨e,ex,ey⟩ := pin
    rw [← ex,← ey]
    exact data.comp.gaps e
  have big : ξ ≤ 2*ξ := by linarith
  exact segment (G:=g.move G) (x:=x) (y:=y) (e₁:=e₁) (e₂:=e₂)
    (P:=p) (H:=H) (N:=N) (v:=v) h seed unit flat uv pl len data.comp.pos
    ((data.cap k).trans big) ((data.shift k).trans big)
    (role (S:=S) (Y:=Y) (f:=G.i) (data.left k) (room.2.1 k) g G.i.injective)
    (role (S:=S) (Y:=Y) (f:=G.j) (data.right k) (room.2.2.1 k) g G.j.injective)
    pin (room.1 gap) hits cuts many

end
end Voronoi.MixedBlocks
