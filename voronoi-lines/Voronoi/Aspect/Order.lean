import Voronoi.Aspect.Witness

/-!
# The same scalar order works for arbitrarily thin sets in one range
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

private theorem same (p : Setup c ε η J) (pt : 0 < θ) (pr : 0 < r)
    (pd : 0 < D) (f : r ≤ 2*R) (high : J*D ≤ θ*r*s) :
    Test J c θ D r R s := by
  have pos := p.pos
  have d := pos_of_mul_pos_right ((mul_pos p.jp pd).trans_le high) (mul_pos pt pr).le
  have l : 8*D ≤ c*(θ*r*s) := by
    linarith only [mul_le_mul_of_nonneg_right p.band pd.le,pd,
      mul_le_mul_of_nonneg_right p.sq (mul_pos p.jp pd).le,mul_le_mul_of_nonneg_left high pos.le]
  exact .inr ⟨by linarith only [l,pd],by
    linarith only [l,mul_le_mul_of_nonneg_left f (mul_pos (mul_pos pos pt) d).le]⟩

private theorem reverse_test (p : Setup c ε η J) (pt : 0 < θ)
    (pd : 0 < D) (pe : 0 < E) (pq : 0 < R) (size : 16384*D < η*E)
    (z : Tilt θ E R Y X W) (h : J*R ≤ r) :
    Test J c θ D r R ‖X-Y‖ := by
  have m := z.size
  rw [norm_sub_rev] at m
  have l : 4*D ≤ c*(θ*R*‖X-Y‖) := by
    linarith only [size,pd,mul_le_mul_of_nonneg_right (p.eh.trans p.ec) pe.le,
      mul_le_mul_of_nonneg_left m p.pos.le]
  have k : R ≤ r := by linarith only [h,pq,mul_le_mul_of_nonneg_right p.high pq.le]
  exact .inr ⟨by
    linarith only [l,mul_le_mul_of_nonneg_left k (mul_nonneg (mul_pos p.pos pt).le (norm_nonneg (X-Y)))],l⟩

theorem Tilt.order (p : Setup c ε η J) (z : Tilt θ D r X Y V) (v : ‖V-T‖ ≤ c) :
    10*c*‖X-Y‖ ≤ inner ℝ T (X-Y) := by
  have g := (real_inner_le_norm (V-T) (X-Y)).trans
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rw [inner_sub_left] at g
  linarith only [g,z.sign,mul_le_mul_of_nonneg_right p.tiny (norm_nonneg (X-Y)),
    norm_nonneg (X-Y)]

theorem Tilt.turns (p : Setup c ε η J) (pt : θ ≤ 1) (pr : 0 < r)
    (z : Tilt θ D r X Y V) (v : ‖V-T‖ ≤ c) (t : ‖T‖ = 1) (band : r ≤ 2*R) :
    Turns c D r R X Y (inner ℝ T X) (inner ℝ T Y) := by
  have n := norm_nonneg (X-Y)
  have f : D ≤ 1000*r*‖X-Y‖ := by
    linarith only [z.size,mul_le_mul_of_nonneg_right pt (mul_nonneg pr.le n)]
  refine ⟨band,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right p.tiny (mul_nonneg pr.le n),
      mul_le_mul_of_nonneg_left f p.pos.le,mul_nonneg pr.le n]
  · rw [← inner_sub_right]
    linarith only [z.order p v,mul_nonneg p.pos.le n]
  rw [← inner_sub_right]
  simpa only [t,one_mul] using real_inner_le_norm T (X-Y)

theorem turns (p : Setup c ε η J) (pt : 0 < θ) (st : θ ≤ 1)
    (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : y ∈ j)
    (pd : 0 < D) (pe : 0 < E)
    (f : Facing S N θ c ε J D i x V) (g : Facing S N θ c ε J E j y W)
    (a : dist (stretch N θ (S.Q j y)) (stretch N θ (S.Q i x)) ≤ 2*ε*D)
    (b : dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j y)) ≤ 2*ε*E)
    (far : J*S.r i ≤ S.r j ∨ 16384*D < η*E)
    (bands : J*S.r i ≤ S.r j ∨ J*S.r j ≤ S.r i ∨ Guard.band S i = Guard.band S j)
    (color : Guard.band S i = Guard.band S j → 16384*D < η*E →
      J*D ≤ max (dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j y)))
        (θ*S.r i*‖normal S i x-normal S j y‖))
    (v : ‖V-T‖ ≤ c) (u : ‖W-T‖ ≤ c) (t : ‖T‖ = 1) :
    Turns c D (S.r i) (S.r j) (normal S i x) (normal S j y)
      (inner ℝ T (normal S i x)) (inner ℝ T (normal S j y)) := by
  have r := S.positive_r _ mi
  have s := S.positive_r _ mj
  have h := f.tilt j mj y my a
  by_cases q : J*S.r i ≤ S.r j
  · exact (h (.inl q)).turns p st r v t
      (by linarith only [q,mul_le_mul_of_nonneg_right p.high r.le,r])
  have d := far.resolve_left q
  rcases bands.resolve_left q with l|l
  · have z := g.tilt _ mi _ mx b (.inl l)
    have z₀ := z.order p u
    have z₁ := (h (reverse_test p pt pd pe s d z l)).order p v
    rw [norm_sub_rev,← neg_sub (normal S i x),inner_neg_right] at z₀
    have k := z.size
    rw [norm_sub_rev] at k
    have e := pos_of_mul_pos_right (pe.trans_le k) (by positivity)
    exfalso
    linarith only [z₀,z₁,mul_pos p.pos e]
  have z := within_band mi mj l
  have low : dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j y)) < J*D := by
    rw [dist_comm]
    linarith only [a,mul_le_mul_of_nonneg_right p.high pd.le,
      mul_le_mul_of_nonneg_right (p.ec.trans p.cap) pd.le,pd]
  exact (h (same p pt r pd z ((le_max_iff.mp (color l d)).resolve_left low.not_ge))).turns
    p st r v t z

end
end Voronoi.Aspect
