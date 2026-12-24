import Voronoi.Soft.Core
import Voronoi.Opposite.Top
import Voronoi.Opposite.Bottom

/-!
# Both tests from the hypotheses on a short pair
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

theorem gap_eq (h : Chords.slope S x y ≤ 1/2) :
    Bundle.gap (S.L y).u (S.L x).u = Chords.slope S x y := by
  exact Flight.gap_small (S.L y).unit (S.L x).unit (h.trans (by norm_num))

theorem Chord.move (b : Chord S a K i x y) (O : R3) :
    Chord (S.inUnits O one_pos) a K i x y := by
  refine ⟨⟨b.hit.mem,b.hit.left,b.hit.right,b.hit.ne⟩,b.big,b.pa,?_,?_,b.cap⟩
  · rw [Clusters.moved_len,size,Clusters.moved_side]
    exact b.width
  rw [Chords.moved_d,size,Clusters.moved_side]
  exact b.slow

structure Parameters (K B η : ℝ) : Prop where
  pk : 1 ≤ K
  pb : 0 < B
  pe : 0 < η
  le : η ≤ (1/20)^2/10000
  short : 1000000000000*K*η ≤ 1
  room : 10000*scale B*K*(2*η) ≤ 1

namespace Chart
variable (p : Chart S D₀ a t K η δ B) (b : Parameters K B η)
include p

theorem small (pb : 0 < B) (m : i ∈ S.M) : 100*a i ≤ 1 := by
  have h := p.thin _ m
  unfold scale at h
  linarith only [h,mul_pos pb (p.setup.pa _ m)]

theorem narrow (pb : 0 < B) (e : S.Hit i x u) : Chords.slope S x u ≤ 1/2 := by
  unfold Chords.slope
  linarith only [p.small pb e.mem,p.setup.tilt _ e.mem _ e.right _ e.left]

theorem chord (pb : 0 < B) (e : S.Hit i x u) (h : Steady S a K i x u) :
    Chord S a K i x u := by
  have k := p.narrow pb e
  exact ⟨e,p.setup.big,p.setup.pa _ e.mem,h.1,by rw [← gap_eq k]; exact h.2,k⟩

include b

theorem short (e : S.Hit i x u) (h : D₀ x) (g : D₀ u) :
    1000000000000*K*ShortPairs.length S i x u ≤ S.d i := by
  linarith only [mul_le_mul_of_nonneg_left (p.tiny e h g) p.setup.pos.le,
    mul_le_mul_of_nonneg_right b.short (S.positive_d _ e.mem).le]

theorem opposite (e : S.Hit i x u) (h : D₀ x) (g : D₀ u) (r : Room S a K B i x u) :
    ∃ T, Opposite.Test S a (scale B) T i x u ∧ S.d i ≤ factor K*T ∧
      1000000*(η*S.d i) ≤ T := by
  obtain ⟨T,lo,v,w⟩ := r
  have k := p.narrow b.pb e
  rw [gap,gap_eq k] at v w
  have t : 1000000*(η*S.d i) ≤ T := by
    apply le_of_mul_le_mul_left _ (one_pos.trans_le (factor_big b.pk))
    unfold factor at *
    linarith only [lo,mul_le_mul_of_nonneg_right b.short (S.positive_d _ e.mem).le]
  refine ⟨T,⟨e,p.setup.pa _ e.mem,by unfold scale; linarith only [b.pb],
    k.trans (by norm_num),?_,v,w⟩,lo,t⟩
  linarith only [p.tiny e h g,t,length_pos e]

theorem covered (e : S.Hit i x u) (h : D₀ x) (g : D₀ u) : Opposite.Covered S a i u x := by
  rcases p.pair e h g with k|k
  · have c := (p.chord b.pb e k).width
    have d := p.short b e h g
    have f := length_pos e
    unfold Opposite.Covered
    rw [length_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (S.positive_d _ e.mem).le)
    unfold size at c
    linarith only [mul_le_mul_of_nonneg_right c f.le,
      mul_le_mul_of_nonneg_right d (norm_nonneg (side S i u x))]
  obtain ⟨T,t,_,l⟩ := p.opposite b e h g k
  exact t.covered (by linarith only [p.tiny e h g,l])

theorem inner (e : S.Hit i x y) (h : D₀ x ∧ D₀ y) : Opposite.Inner S a K i x y := by
  exact ⟨by linarith only [p.short b e h.1 h.2,mul_pos p.setup.pos (length_pos e)],
    p.small b.pb e.mem,e,p.covered b e.symm h.2 h.1,p.covered b e h.1 h.2⟩

theorem lever (e : S.Hit i x u) (h : D₀ x) (g : D₀ u) (r : Steady S a K i x u) (O : R3) :
    Lever (S.inUnits O one_pos) a K (scale B) (2*η*S.d i) (scale B*(a i*S.d i)) i x u := by
  have v := (p.chord b.pb e r).move O
  have k : 1 ≤ scale B := by unfold scale; linarith only [b.pb]
  have d := S.positive_d _ e.mem
  refine ⟨v,?_,k,?_,?_,?_,?_⟩
  · rw [Chords.moved_d]
  · rw [Chords.moved_d,← mul_assoc]
    exact mul_le_of_le_one_left d.le (p.thin _ e.mem)
  · rw [size,Clusters.moved_side]
    exact (p.setup.band_top e.mem e.right e.left).trans
      (le_mul_of_one_le_left (mul_pos v.pa d).le k)
  · rw [Clusters.moved_len]
    linarith only [p.tiny e h g,mul_pos b.pe d]
  rw [Chords.moved_d]
  linarith only [mul_le_mul_of_nonneg_right b.room d.le]

end Chart

end
end Voronoi.Soft
