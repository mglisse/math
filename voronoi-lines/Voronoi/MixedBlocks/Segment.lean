import Voronoi.MixedBlocks.Interval
import Voronoi.Log.MixedBand

/-!
# One good interval suffices
-/

namespace Voronoi.MixedBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Local Height Mixed Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m q n b D : ℕ} {S : Sample E} {G : TestGraph S q}
variable {u : Units E} {N v e₁ e₂ : E} {c K J H P ξ μ σ C η R : ℝ}
variable {x y : S.label} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}

theorem segment (d : Mixed.Precision c K J μ σ ξ n a) (seed : Frame E)
    (unit : ‖N‖ = 1) (flat : z N v = 0) (uv : ‖v‖ = 1) {l u : ℝ} (pl : 0 < l) (len : 2*l ≤ u)
    (ph : 0 < H) (cap : H/l ≤ ξ) (shift : |P|/l ≤ ξ)
    (left : Mixed.Family N G.A e₁ P H K ξ (Icc l u))
    (right : Mixed.Family N G.B e₂ P H K ξ (Icc l u))
    (pin : Has G x y)
    (gap : c ≤ offset N H P (S.L x)-offset N H P (S.L y))
    (hits : ∀ t ∈ Icc l u, ∀ e ∈ G.edges,
      Mixed.Hit G.A G.B (G.l e) (G.m e) N v t H c K ξ)
    (cuts : Mixed.Cuts E q m D)
    (many : Log.defects q D < n) : SixEdges.Blocks G := by
  obtain ⟨w,rfl,sc,bw,rfl⟩ := units unit ph pl (cap.trans d.small) P
  have sub : Icc w.B (2*w.B) ⊆ Icc l u := by
    rw [bw]
    exact Icc_subset_Icc le_rfl len
  rw [← bw] at sc shift cap
  exact interval d seed ph sc cap shift flat uv
    (left.subset sub) (right.subset sub)
    pin gap (fun t ht => hits _ (sub ht)) (cuts.second G w) many

end
end Voronoi.MixedBlocks
