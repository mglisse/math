import Voronoi.AngularScale.Order

/-!
# The earlier neighbor forces a large offset on the nearer right endpoint
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

def jump (K : ℝ) := 10000*K

structure Scale (ε K : ℝ) : Prop where
  big : 1 ≤ K
  pos : 0 < ε
  tiny : ε ≤ η
  small : 48*jump K*ε ≤ η

theorem Scale.large (g : Scale ε K) : 10000 ≤ jump K := by
  unfold jump
  linarith only [g.big]

theorem Scale.window (g : Scale ε K) (pt : 0 < θ) (size : θ ≤ 1) (hx : |x| ≤ ε*θ) :
    Window ε θ x := ⟨g.pos.le,g.tiny.trans (by norm_num [η]),pt,size,hx⟩

theorem Scale.allowed (g : Scale ε K) (pt : 0 < θ) (pr : 0 < r) :
    jump K*(48*ε*r*θ) ≤ η*r*θ := by
  linarith only [mul_le_mul_of_nonneg_right g.small (mul_pos pr pt).le]

theorem scales (d : Decomposition E 1) : ∃ p : Polar.Parameters E 1, Scale p.ε p.K := by
  obtain ⟨K,M,u,v,e,p,g⟩ := tune d.factor d.enough
  have pk := (g e p le_rfl).pk
  have pj : 0 < jump K := by unfold jump; positivity
  let ε := min e (η/(48*jump K))
  have pos : 0 < ε := lt_min p (by unfold η; positivity)
  have st := g ε pos (min_le_left _ _)
  have tiny := st.tiny.trans (by norm_num [η] : η ≤ 1/1000)
  have a : ε ≤ η/(48*jump K) := min_le_right _ _
  have small : 48*jump K*ε ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp a
  exact ⟨⟨d,ε,tiny,K,M,u,v,st⟩,st.kbig,pos,st.tiny,small⟩

/-- At the height of cd the middle label b is too far from the origin
for blocking to be applicable in the reverse direction. -/
theorem Scene.large (s : Scene F f L ε K θ H X) (g : Scale ε K)
    (ab : F a b) (cb : F c b) (cd : F c d)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d) (off : ‖(L c).p‖ ≤ ‖(L b).p‖) :
    jump K*(48*ε*H c d*θ) < ‖(L b).p‖ := by
  have v := s.center ab
  have low : ‖(L c).p‖ ≤ η*H a b*θ := off.trans (v.off₂.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.tiny v.pos.le) s.pos.le))
  have ct := s.orient cb
  have high := s.middle ab cd (.inl rfl) ac ct low
  refine lt_of_not_ge fun h => s.apart ab cd ac ct bd high ?_
  exact s.middle cd ab (.inr rfl) ct bd (h.trans (g.allowed s.pos (s.center cd).pos))

theorem Scene.far (s : Scene F f L ε K θ H X) (g : Scale ε K)
    (ab : F a b) (cb : F c b) (cd : F c d)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d) (off : ‖(L c).p‖ ≤ ‖(L b).p‖) :
    2*‖(L c).p‖ < ‖(L b).p‖ := by
  have w := mul_le_mul_of_nonneg_right g.large
    (mul_pos (mul_pos g.pos (s.center cd).pos) s.pos).le
  linarith only [w,s.large g ab cb cd ac bd off,(s.center cd).off₁,norm_nonneg (L c).p]

end
end Voronoi.AngularScale
