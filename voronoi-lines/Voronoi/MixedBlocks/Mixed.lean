import Voronoi.MixedBlocks.Slices
import Voronoi.Exposure.MixedBand

/-!
# Resolving a mixed projection on one test graph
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

structure Views (A : Series S (S.rad N) n R) (G : TestGraph S q) (ξ : ℝ) : Prop where
  left : Cluster G.A ξ
  right : Cluster G.B ξ
  choose : ∃ z : Series.Choices A G (fun _ _ _ => ()),
    ∀ i e j f, ‖S.T N (z.take i e)-S.T N (z.take j f)‖ ≤ ξ

theorem order (seed : Frame R3) (cuts : Mixed.Cuts R3 q m D)
    (prec : Mixed.Precision (r.lower/2) (2*r.upper) J μ σ (2*ξ) (Log.defects q D+1) a)
    (sep : Separation r ξ R) (orig : Mixed.Context G N r ξ)
    {A : Series S (S.rad N) (m+loss d (cap q)+1+2) (2*R)} (views : Views A G ξ) :
    SixEdges.Blocks G := by
  obtain ⟨i,hi⟩ := G.exists_edge
  obtain ⟨e,_,peak⟩ := exists_max_image G.edges (difference N G) ⟨i,hi⟩
  let x := G.x e
  let y := G.y e
  have pin : G.Has x y := ⟨e,rfl,rfl⟩
  obtain ⟨z,tag⟩ := views.choose
  let v := S.T N (z.take 0 e)
  have uv : ‖v‖ = 1 := orig.away.unit r.pc (z.hit 0 e).mem
  let H := Mixed.gap N (S.L x) (S.L y)
  obtain ⟨L,U,w⟩ := A.windows (by norm_num) (by linarith only [sep.two])
    (fun _ hi => orig.pos hi)
  have data := slices orig sep w pin (fun f => peak _ (mem_univ f))
    views.left views.right z (v:=v) (fun k f => tag k f 0 e)
  obtain ⟨δ,wid⟩ := Outer.margin w.apart
  obtain ⟨Y,room,g⟩ := realize (prepare x y N v (Arc.direction N ξ (S.L x)) (Arc.direction N ξ (S.L y))
    (Height.z N (S.L x).p) H wid.pos r.lower_pos (by linarith only [r.upper_bd] : 0 < r.upper)
    orig.fine.pos w.pos U)
  let P := fun (e : G.edge) (t : ℝ) =>
    Mixed.Hit (g.move G).A (g.move G).B (G.l e) (G.m e) N v t H (r.lower/2) (2*r.upper) (2*ξ)
  by_contra fail
  have count : (univ : Finset (Fin (m+loss d (cap q)+1))).card ≤ m+loss d (cap q) := by
    refine wid.blocks G (S.rad N) (P:=P) (cuts.first (g.move G) _ _ _ _ _ _)
      (seen g room data) univ ?_
    intro k _ h
    exact fail (transfer prec seed orig.axis.unit (S.flat orig.axis.unit _) uv orig.fine.pos
      g room k (w.pos k) (w.long k) data pin h cuts (Nat.lt_succ_self _))
  rw [card_univ,Fintype.card_fin] at count
  exact Nat.not_succ_le_self _ count

end
end Voronoi.MixedBlocks
