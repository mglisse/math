import Voronoi.AngularScale.Score

/-!
# The sum of the two stations fixes the edge scale
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}
variable {o W : ℝ} {ω : Fin m → ℝ}

theorem signed {u p v A : ℝ} (pu : 0 < u) (pw : 0 < W)
    (l : u/2 ≤ v) (r : v ≤ 2*u)
    (ll : W*u ≤ 4*p) (rr : p ≤ 4*W*u)
    (e : |p+v*A| ≤ p/2) : -16*W ≤ A ∧ A ≤ -W/16 := by
  have pv := (half_pos pu).trans_le l
  obtain ⟨a,b⟩ := abs_le.mp e
  constructor
  · apply le_of_mul_le_mul_left _ pv
    linarith only [a,rr,mul_le_mul_of_nonneg_left l pw.le,mul_pos pw pu]
  · apply le_of_mul_le_mul_left _ pv
    linarith only [b,ll,mul_le_mul_of_nonneg_left r pw.le]

namespace Moment
variable (s : Moment F f L ε K θ H X w o)
include s

theorem negative (e : F c b) (p : 0 < P f L θ c b) :
    -16*(w c b*o) ≤ avg f L θ (H c b) (X c b) c b ∧
    avg f L θ (H c b) (X c b) c b ≤ -(w c b*o)/16 := by
  have t := s.tilt (fst e) (snd e) (s.orient e) (s.center e).width
  have l := s.lower e
  have u := s.upper e
  have a := s.tied e
  rw [abs_of_pos p] at l u a
  exact signed (s.positive e) (s.scaled e) t.1 t.2 l u a

theorem positive_avg (e : F c b) (p : P f L θ c b ≤ 0) :
    w c b*o/16 ≤ avg f L θ (H c b) (X c b) c b := by
  have t := s.tilt (fst e) (snd e) (s.orient e) (s.center e).width
  have l := s.lower e
  have u := s.upper e
  have a := s.tied e
  rw [abs_of_nonpos p] at l u a
  have y := signed (A:=-avg f L θ (H c b) (X c b) c b)
    (s.positive e) (s.scaled e) t.1 t.2 l u (by
      rw [mul_neg,← neg_add,abs_neg]
      exact a)
  linarith only [y.2]

theorem size_weight (e : F c b) : w c b ≤ 48*ε*H c b*θ := by
  obtain ⟨l,u⟩ := abs_le.mp (s.bound e)
  rcases lt_or_ge 0 (P f L θ c b) with p|p
  · linarith only [l,(s.negative e p).2,s.increase e]
  · linarith only [u,s.positive_avg e p,s.increase e]

theorem gap (ab : F a b) (cb : F c b) (cd : F c d)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d) :
    jump K*w c d < ‖(L b).p‖ := by
  have j := s.basic.large
  exact (mul_le_mul_of_nonneg_left (s.size_weight cd) (by linarith only [j])).trans_lt
    (s.large s.basic ab cb cd ac bd (s.heights cb))

end Moment

end
end Voronoi.AngularScale
