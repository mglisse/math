import Voronoi.Rate.Shift

/-!
# One window suffices at large heights
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent Exponent.Nearest

namespace Forward

open Series Count

variable {q l b : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ u v M R D : ℝ} {w : Finset S.label → ℝ} {γ : Type}

open Metric Height

theorem tall_entry (d : Tall.Band S N K) (e : G.edge) {i j : Finset S.label}
    (hi : S.Hit i (G.x e) (G.y e)) (hj : S.Hit j (G.x e) (G.y e))
    (large : 200*K^2*S.Z N i ≤ S.Z N j) :
    tall (bundle G N 0 K (1/8) p e) (S.Z N i) (S.X i) := by
  have box {X : R3} (h : ‖X‖ ≤ K) : X ∈ closedBall 0 K := by
    rwa [mem_closedBall,dist_zero_right]
  exact ⟨d.big,rfl,box (d.center hi.mem),d.center hi.mem,
    ⟨box (d.proj hi.mem hi.left),(d.high _ hi.mem _ hi.left).bound,
      d.depth hi.mem hi.left hj.mem hj.left large⟩,
    ⟨box (d.proj hi.mem hi.right),(d.high _ hi.mem _ hi.right).bound,
      d.depth hi.mem hi.right hj.mem hj.right large⟩,G.wins hi⟩

theorem shifted_ball {X Y Z : R3} (big : 1 ≤ K) (limit : K*(9/p) ≤ ξ/4)
    (box : ‖X-Z‖ < ξ/4) (moved : ‖K⁻¹ • X - K⁻¹ • Y‖ ≤ 9/p) :
    Y ∈ closedBall Z (ξ/2) := by
  have k := zero_lt_one.trans_le big
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr k),
    inv_mul_le_iff₀ k] at moved
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans (by
    rw [norm_sub_rev Y]
    linarith only [box,moved,limit])

def Mesh (tag : R3 → Fin b) (K ξ : ℝ) :=
  ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → tag x = tag y → ‖x-y‖ < ξ/4

theorem tall_test (d : Tall.Band S N K) (first : Shift tall reduced q k m)
    (cuts : Second q n) (prec : Tall.Precision K (1/8) ξ (Tall.count q n))
    (s : Tall.Ratios K ξ M R) (pp : 2 ≤ p) (limit : K*(9/p) ≤ ξ/4)
    {tag : R3 → Fin b} (close : Mesh tag K ξ)
    {A : Series S (S.Z N) (m+1+2) (room M R (p^k))}
    (z : Record A G (Tall.tag S N tag)) : G.Outcome := by
  have pm : 1 ≤ M := by linarith only [s.expand]
  have pr := d.big.trans (s.large d.big)
  obtain ⟨C,c,all⟩ := first G N 0 K (1/8) p pp
  obtain ⟨j,l,r,w,safe⟩ := window A pm pr (one_le_pow₀ (by linarith only [pp]))
    (fun _ hi => d.pos hi) C c
  let last := Fin.last (m+1+1)
  obtain ⟨f,hf,low⟩ := exists_min_image (A.part last) (S.Z N) (A.full _)
  let H := S.Z N f
  have ph : 0 < H := d.pos (A.sub _ hf)
  have tail (e) : ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i :=
    ⟨_,z.hit last e,low _ (z.inside last e)⟩
  let step := middle j
  have span (e) := w.within _ (z.inside step e)
  obtain ⟨e,_⟩ := G.exists_edge
  let i := z.take step e
  have a := z.hit step e
  have gap := s.gap d.big ((d.tall _ a.mem).trans (span e).2) le_rfl (w.high _ hf)
  let W := S.W N i
  let Q := Tall.axis N (S.X i) (G.A (G.l e))
  let T := Tall.axis N (S.X i) (G.B (G.m e))
  refine prec.interval Frame.euclidean d.unit d.big ph (G.last d ph tail) G.proper
    G.usedLeft G.usedRight (Tall.narrow W ξ) (Tall.narrow Q ξ) (Tall.narrow T ξ) gap ?_
    (cuts G) (Tall.many G n) G.exists_edge G.pair
  intro t ht g _
  have h := z.hit step g
  have eq := z.same step g e
  obtain ⟨j',hj',big⟩ := tail g
  have le := le_mul_of_one_le_left (w.pos.trans_le w.nonempty).le pm
  have far := (mul_le_mul s.advance (span g).2 (d.pos h.mem).le (zero_le_one.trans pr)).trans
    ((mul_le_mul_of_nonneg_left le (zero_le_one.trans pr)).trans ((w.high _ hf).trans big))
  have ok := tall_entry (p:=p) d g h hj' far
  obtain ⟨Y,⟨_,ey,mk⟩,move⟩ := all _ _ w.pos safe g (S.Z N (z.take step g))
    ⟨(span g).1,(span g).2.trans le⟩ _ ok t ⟨(span g).2.trans ht.1,ht.2⟩
  exact ⟨Y,ey,shifted_ball d.big limit
    (close _ _ (d.center h.mem) (d.center a.mem) (congrArg Prod.fst eq)) (move 0),
    mk.bound,⟨shifted_ball d.big limit
      (close _ _ (d.proj h.mem h.left) (d.proj a.mem a.left) (congrArg (fun u => u.2.1) eq))
      (move 1),mk.left.foot,mk.left.depth⟩,
    ⟨shifted_ball d.big limit
      (close _ _ (d.proj h.mem h.right) (d.proj a.mem a.right) (congrArg (fun u => u.2.2) eq))
      (move 2),mk.right.foot,mk.right.depth⟩,mk.win⟩

end Forward


end Voronoi.Rate
