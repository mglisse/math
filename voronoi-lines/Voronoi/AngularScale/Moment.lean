import Voronoi.AngularScale.Clock

/-!
# Comparing the central direction and offset at a good step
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

structure Moment (F : α → α → Prop) (f : Frame E) (L : α → Site E) (ε K θ : ℝ)
    (H X w : α → α → ℝ) (o : ℝ) : Prop extends Scene F f L ε K θ H X where
  basic : Scale ε K
  farOff : ∀ ⦃c b⦄, F c b → 2*‖(L c).p‖ < ‖(L b).p‖
  later : ∀ ⦃c b⦄, F c b → ‖(L b).p‖ < w c b
  one : 1 ≤ o
  scale : ∀ ⦃c b⦄, F c b →
    w c b * o * peak f ((L b).u-(L c).u) θ = peak f ((L b).p-(L c).p) θ
  sign : ∀ ⦃c b h l⦄, F c b → F h l → 0 < P f L θ c b → 0 < P f L θ h l

theorem Clock.read (c : Clock G f L T w ω) (g : Scale ε K)
    (k : Fin m) (s : Scene F f L ε K (T k) H X)
    (sub : ∀ ⦃i j⦄, F i j → G i j) :
    Moment F f L ε K (T k) H X w (ω k) :=
  ⟨s,g,fun _ _ e => c.far (sub e),fun _ _ e => c.later (sub e),
    c.one k,fun _ _ e => c.scale k (sub e),fun _ _ _ _ p q => c.sign k (sub p) (sub q)⟩

namespace Moment

variable (s : Moment F f L ε K θ H X w o)
include s

theorem heights (e : F c b) : ‖(L c).p‖ ≤ ‖(L b).p‖ := by
  linarith only [s.farOff e,norm_nonneg (L c).p]

theorem mass (e : F c b) : 0 < w c b := (norm_nonneg _).trans_lt (s.later e)
theorem increase (e : F c b) : w c b ≤ w c b*o :=
  le_mul_of_one_le_right (s.mass e).le s.one
theorem scaled (e : F c b) : 0 < w c b*o := (s.mass e).trans_le (s.increase e)

theorem spread (e : F c b) : θ*‖(L b).p‖ ≤ 8*|P f L θ c b| := by
  have v := off_span s.basic (s.near (fst e)) (s.near (snd e)) s.pos s.size (s.farOff e)
  have st := s.off (snd e) (fst e)
  unfold Frame.Stable at st
  unfold P
  rw [Frame.dotV,zero_mul,add_zero]
  linarith only [v,st]

theorem lower (e : F c b) : w c b*o*D f L θ c b ≤ 4*|P f L θ c b| := by
  have d := center_bound f ((L b).u-(L c).u) s.pos
  have z := s.positive e
  unfold D at z ⊢
  rw [abs_of_pos z] at d
  have a := mul_le_mul_of_nonneg_left d (s.scaled e).le
  unfold P
  linarith only [a,s.scale e,peak_bound s.pos (s.off (snd e) (fst e))]

theorem upper (e : F c b) : |P f L θ c b| ≤ 4*(w c b*o)*D f L θ c b := by
  have d := peak_bound s.pos (s.dir (snd e) (fst e))
  have z := s.positive e
  unfold D at z ⊢
  rw [abs_of_pos z] at d
  have a := mul_le_mul_of_nonneg_left d (s.scaled e).le
  unfold P
  linarith only [a,s.scale e,center_bound f ((L b).p-(L c).p) s.pos]

end Moment

end
end Voronoi.AngularScale
