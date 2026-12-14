import Voronoi.Exponent.TallGaps

/-!
# Exclusion on one diameter band, with an explicit last block

The boxes restricting the witnesses to regions of small diameter
are three ordinary closed balls. This matters for the format of
the remaining one-parameter cut input.
-/

namespace Voronoi.Exponent.Tall

open Height Finset Nearest Local Set Metric
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {q m n D b : ℕ} {G : TestGraph S q}
variable {K M R ξ : ℝ}

structure Cuts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q m D : ℕ) :
    Prop where
  first : ∀ {S : Sample E} (G : TestGraph S q) (N W Q T : E) (K c ξ : ℝ),
    FewCuts G.edges (fun e => Hit N G.A G.B (G.l e) (G.m e)
      (closedBall W ξ) (closedBall Q ξ) (closedBall T ξ) K c) m
  second : ∀ {S : Sample E} (G : TestGraph S q) (w : Units E), CutsAt w G.A G.B G.edges G.l G.m D

def count (q D : ℕ) := D + ((9*q+6)+(9*q+6))^2+1

theorem many (G : TestGraph S q) (D : ℕ) :
    D + (Fintype.card G.I + Fintype.card G.J)^2 < count q D :=
  Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add G.capL G.capR) 2) _)

noncomputable def tag (S : Sample E χ) (N : E) (code : E → Fin b)
    (i : Finset S.label) (x y : S.label) :=
  (code (S.W N i),code (axis N (S.X i) (S.L x)),code (axis N (S.X i) (S.L y)))

omit [InnerProductSpace ℝ E] in
theorem narrow (W : E) (ξ : ℝ) : Narrow (closedBall W (ξ/2)) ξ := by
  intro x hx y hy
  rw [← dist_eq_norm]
  linarith only [dist_triangle_right x y W,mem_closedBall.mp hx,mem_closedBall.mp hy]

theorem Band.proj (a : Band S N K) {i : Finset S.label} (hi : i ∈ S.M) {x} (hx : x ∈ i) :
    ‖axis N (S.X i) (S.L x)‖ ≤ K := (h_bound a.unit _).trans (a.high i hi x hx).bound

theorem Band.exclude {S : Sample E} {G : TestGraph S q} (d : Band S N K) (seed : Frame E) (cuts : Cuts E q m D)
    (prec : Precision K (1/8) ξ (count q D)) (s : Ratios K ξ M R) {code : E → Fin b}
    (close : ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → code x = code y → ‖x-y‖ < ξ/2)
    {A : Series S (S.Z N) (m+1+2) (M*R)}
    (z : Series.Choices A G (tag S N code)) : G.Outcome := by
  have pm : 1 ≤ M := by linarith only [s.expand]
  have pr := d.big.trans (s.large d.big)
  obtain ⟨L,U,w⟩ := A.windows pm pr (fun _ hi => d.pos hi)
  let last := Fin.last (m+1+1)
  obtain ⟨f,hf,low⟩ := exists_min_image (A.part last) (S.Z N) (A.full _)
  let H := S.Z N f
  have ph : 0 < H := d.pos (A.sub _ hf)
  have tail (e) : ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i :=
    ⟨_,z.hit last e,low _ (z.inside last e)⟩
  have gaps (k) : Gap (L k) (U k) H K ξ := by
    obtain ⟨x,hx,eq⟩ := w.first k
    exact s.gap d.big ((d.tall x (A.sub _ hx)).trans_eq eq.symm) (w.long k) (w.future k f hf)
  have size (k) (e) : 200*K^2*S.Z N (z.take (Series.middle k) e) ≤ H := by
    have r := (w.within k _ (z.inside (Series.middle k) e)).2
    exact (mul_le_mul s.advance r (d.pos (z.hit _ _).mem).le (zero_le_one.trans pr)).trans
      (w.future _ _ hf)
  obtain ⟨e,_⟩ := G.exists_edge
  let i := z.take 0 e
  have a := z.hit 0 e
  let W := S.W N i
  let Q := axis N (S.X i) (G.A (G.l e))
  let T := axis N (S.X i) (G.B (G.m e))
  have box {x y : E} (bx : ‖x‖ ≤ K) (by' : ‖y‖ ≤ K) (same : code x = code y) :
      x ∈ closedBall y (ξ/2) := mem_closedBall.mpr (by rw [dist_eq_norm]; exact (close _ _ bx by' same).le)
  have hits (k) (_ : k ∈ Finset.univ) (g) (_ : g ∈ G.edges) :
      ∃ t ∈ Icc (L k) (U k), Hit N G.A G.B (G.l g) (G.m g) (closedBall W (ξ/2))
        (closedBall Q (ξ/2)) (closedBall T (ξ/2)) K (1/8) t := by
    have h := z.hit (Series.middle k) g
    have eq := z.same (Series.middle k) g 0 e
    obtain ⟨j,hj,big⟩ := tail g
    have gap := (size k g).trans big
    exact ⟨_,w.within k _ (z.inside _ _),_,rfl,
      box (d.center h.mem) (d.center a.mem) (congrArg Prod.fst eq),d.center h.mem,
      ⟨box (d.proj h.mem h.left) (d.proj a.mem a.left) (congrArg (fun u => u.2.1) eq),
        (d.high _ h.mem _ h.left).bound,d.depth h.mem h.left hj.mem hj.left gap⟩,
      ⟨box (d.proj h.mem h.right) (d.proj a.mem a.right) (congrArg (fun u => u.2.2) eq),
        (d.high _ h.mem _ h.right).bound,d.depth h.mem h.right hj.mem hj.right gap⟩,
      G.wins h⟩
  exact prec.blocks seed d.unit d.big ph (G.last d ph tail) G.proper G.usedLeft G.usedRight
    (narrow W ξ) (narrow Q ξ) (narrow T ξ) w.spans (fun k _ => gaps k) hits
    (cuts.first G _ _ _ _ _ _ _) (cuts.second G) (many G D) G.exists_edge G.pair

end Voronoi.Exponent.Tall
