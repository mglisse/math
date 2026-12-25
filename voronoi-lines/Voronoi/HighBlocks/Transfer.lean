import Voronoi.TallBlocks.Interval
import Voronoi.Exposure.VerticalRoom

/-!
# Keeping one vertical interval after perturbation
-/

namespace Voronoi.HighBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Exposure Height Tall Metric
open scoped Classical
noncomputable section

variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {δ γ ξ K H M R B : ℝ} {N W Q T : R3}

def Cluster (A : Series S (S.Z N) n B) (G : TestGraph S q) (W Q T : R3) (ξ : ℝ) :=
  ∀ e k, ∃ i ∈ A.part k, S.Hit i (G.x e) (G.y e) ∧ dist (S.W N i) W < ξ/2 ∧
    dist (axis N (S.X i) (S.L (G.x e))) Q < ξ/2 ∧ dist (axis N (S.X i) (S.L (G.y e))) T < ξ/2

theorem transfer (orig : Band S N K) (seed : Frame R3) (cuts : Tall.Cuts R3 q m D)
    (prec : TallBlocks.Fine (2*K) (1/16) γ ξ (Log.defects q D+1))
    (s : Ratios (2*K) ξ M R) (far : 2*γ ≤ ‖Q-T‖)
    {A : Series S (S.Z N) (m+loss d (cap q)+1+2) (M*R)} (p : Cluster A G W Q T ξ) :
    SixEdges.Blocks G := by
  have pm : 1 ≤ M := by linarith only [s.expand]
  have big : 1 ≤ 2*K := by linarith only [orig.big]
  have two : 2 ≤ R := le_trans (by linarith only [orig.big] : 2 ≤ 2*K) (s.large big)
  have pr : 1 ≤ R := by linarith only [two]
  obtain ⟨L,U,w⟩ := A.windows pm pr (fun _ hi => orig.pos hi)
  let last := Fin.last (m+loss d (cap q)+1+1)
  obtain ⟨f,hf,low⟩ := exists_min_image (A.part last) (S.Z N) (A.full _)
  let H := S.Z N f
  have ph : 0 < H := orig.pos (A.sub _ hf)
  have tail (e) : ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i := by
    obtain ⟨j,hj,b,_⟩ := p e last
    exact ⟨j,b,low _ hj⟩
  have gaps (k) : Gap (L k) (U k) H (2*K) ξ := by
    obtain ⟨a,ha⟩ := A.full 0
    exact s.gap big ((mul_le_mul two (orig.tall a (A.sub _ ha))
      (by linarith only [big]) (zero_le_one.trans pr)).trans (w.past k a ha))
      (w.long k) (w.future k f hf)
  obtain ⟨δ,wid⟩ := Outer.margin w.apart
  obtain ⟨Y,r,mv⟩ := realize (High.prepare orig ph wid.pos L U W Q T ξ)
  let P := fun (e : G.edge) => Tall.Hit N (mv.move G).A (mv.move G).B
    (G.l e) (G.m e) (closedBall W (ξ/2)) (closedBall Q (ξ/2)) (closedBall T (ξ/2)) (2*K) (1/16)
  by_contra fail
  have count : (univ : Finset (Fin (m+loss d (cap q)+1))).card ≤ m+loss d (cap q) := by
    refine wid.blocks G (S.Z N) (P:=P) (cuts.first (mv.move G) _ _ _ _ _ _ _) ?_ univ ?_
    · intro k clear e
      obtain ⟨j,hj,h,hW,hQ,hT⟩ := p e (Series.middle k)
      obtain ⟨a',ha',late⟩ := tail e
      have inspan := w.within k _ hj
      have adv : 200*K^2 ≤ R := by linarith only [s.advance,sq_nonneg K]
      have gap : 200*K^2*S.Z N j ≤ S.Z N a' :=
        (mul_le_mul adv inspan.2 (orig.pos h.mem).le (zero_le_one.trans pr)).trans
          ((w.future _ _ hf).trans late)
      have ready := on_edge G e clear inspan h
      have z := r.2 j _ _ (labels G) k h inspan hW hQ hT
        (orig.depth h.mem h.left ha'.mem ha'.left gap) (orig.depth h.mem h.right ha'.mem ha'.right gap)
      exact ⟨_,z.height,_,rfl,z.center,z.bound,z.left,z.right,mv.win (e:=e) ready⟩
    · intro k _ h
      exact fail (TallBlocks.interval (G:=mv.move G) prec (Nat.lt_succ_self _) seed orig.unit big ph
        (High.moved orig ph mv r (G:=G) tail) (narrow W ξ) (narrow Q ξ) (narrow T ξ)
        (TallBlocks.separated prec.1 far) (gaps k) h (cuts.second _))
  rw [card_univ,Fintype.card_fin] at count
  exact Nat.not_succ_le_self _ count

end
end Voronoi.HighBlocks
