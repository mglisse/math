import Voronoi.Departure.Gain

/-!
# Interpolating a projected inequality between observations
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

theorem between (a : s ≤ t) (b : t ≤ y)
    (l : view f s p ≤ K*view f s u) (h : view f y p ≤ K*view f y u) :
    view f t p ≤ K*view f t u := by
  unfold view at *
  rcases le_total (inner ℝ p f.T) (K*inner ℝ u f.T) with e|e
  · linarith only [l,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr e)]
  · linarith only [h,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr e)]

theorem abs_between (a : s ≤ t) (b : t ≤ y)
    (l : |view f s p| ≤ K*view f s u) (h : |view f y p| ≤ K*view f y u) :
    |view f t p| ≤ K*view f t u := by
  rw [abs_le] at l h ⊢
  refine ⟨neg_le.mp ?_,between a b l.2 h.2⟩
  have v := between (K:=K) (f:=f) (p:=-p) (u:=u) a b
    (by rw [view_flip]; exact neg_le.mp l.1) (by rw [view_flip]; exact neg_le.mp h.1)
  rwa [view_flip] at v

/-- Small witnesses on either side need not have comparable heights. -/
def Bracket (f : Frame E) (i j : Site E) (Z : E) (t K : ℝ) :=
  |view f t (offset i j Z)| ≤ 30*K*view f t (j.u-i.u)

structure SmallTie (f : Frame E) (i j : Site E) (Z : E) (t K : ℝ) : Prop
    extends Pair f i j Z t where
  hit : ∃ X x r, Ray f i X t x r ∧ j.score X = i.score X ∧
    |travel i Z X| ≤ K ∧ ‖j.foot X-i.foot X‖ ≤ K ∧
    Local i j Z t r (travel i Z X)

theorem SmallTie.bound (g : SmallTie f i j Z t K) : Bracket f i j Z t K := by
  obtain ⟨X,x,r,h,e,u,v,w⟩ := g.hit
  exact g.toPair.small_tie h e u v w

theorem bracket {g : ℝ → ℝ} (rate : Growth g) (p : 0 < K) (ps : 0 < g s) (pt : 0 < g t)
    (lo : SmallTie f i j Z s (K*g s/4)) (hi : SmallTie f i j Z y (K*g y/4))
    (mid : Pair f i j Z t) (l : s ≤ t) (h : t ≤ y) : Bracket f i j Z t (K*g t) := by
  have a := lo.bound
  have b := hi.bound
  unfold Bracket at a b ⊢
  rcases rate lo.pt l h with same|rapid
  · rw [same.1] at a
    rw [same.2] at b
    linarith only [abs_between l h a b,mul_pos (mul_pos p pt) mid.pos]
  · have u := extrapolate l lo.pt lo.stable mid.slope a (by positivity) mid.pos
      (B:=30*(K*g t/4)) (by linarith only [mul_le_mul_of_nonneg_left rapid p.le])
    linarith only [u]

end
end Voronoi.Departure
