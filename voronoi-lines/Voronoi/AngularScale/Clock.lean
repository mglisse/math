import Voronoi.AngularScale.Letters

/-!
# Weights chosen at a single step common to the class
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

structure Clock (F : α → α → Prop) (f : Frame E) (L : α → Site E)
    (T : Fin m → ℝ) (w : α → α → ℝ) (ω : Fin m → ℝ) : Prop where
  far : ∀ ⦃c b⦄, F c b → 2*‖(L c).p‖ < ‖(L b).p‖
  later : ∀ ⦃c b⦄, F c b → ‖(L b).p‖ < w c b
  one : ∀ k, 1 ≤ ω k
  scale : ∀ k, ∀ ⦃c b⦄, F c b →
    w c b * ω k * peak f ((L b).u-(L c).u) (T k) = peak f ((L b).p-(L c).p) (T k)
  sign : ∀ k, ∀ ⦃c b h l⦄, F c b → F h l → 0 < P f L (T k) c b → 0 < P f L (T k) h l

theorem at_minimum (g : Scale ε K)
    (a : Small f (L c) ε t) (b' : Small f (L b) ε t) (pt : 0 < t) (size : t ≤ 1)
    (far : 2*‖(L c).p‖ < ‖(L b).p‖)
    (eq : x * peak f ((L b).u-(L c).u) t = peak f ((L b).p-(L c).p) t) :
    ‖(L b).p‖ < x := by
  let v := (L b).p-(L c).p
  have pm : 0 < ‖(L b).p‖ := (mul_nonneg (by norm_num) (norm_nonneg _)).trans_lt far
  have lower : t*‖(L b).p‖ ≤ 8*peak f v t := by
    have d := off_span g a b' pt size far
    change _ ≤ 4*(|inner ℝ v f.N|+t*|inner ℝ v f.T|) at d
    unfold peak
    linarith only [d,le_max_left |inner ℝ v f.N| (t*|inner ℝ v f.T|),
      le_max_right |inner ℝ v f.N| (t*|inner ℝ v f.T|)]
  rw [← eq] at lower
  have pn : 0 ≤ peak f ((L b).u-(L c).u) t :=
    le_sup_of_le_left (abs_nonneg _)
  have px : 0 < x := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h pn,lower,mul_pos pt pm]
  have z := mul_le_mul_of_nonneg_left (dir_peak a b' pt) px.le
  have lt : 16*ε < 1 := by linarith only [g.tiny.trans (by norm_num [η] : η ≤ 1/1000000)]
  apply lt_of_mul_lt_mul_left _ pt.le
  linarith only [lower,z,mul_lt_mul_of_pos_right lt (mul_pos px pt)]

theorem launched (s : Run F f L ε K T n) (g : Scale ε K) (le : n ≤ m) (pm : 0 < m)
    (far : ∀ ⦃c b⦄, F c b → 2*‖(L c).p‖ < ‖(L b).p‖)
    (u : Letter) (code : ∀ ⦃c b⦄, F c b → ∀ i, Has f L (T i) u c b) :
    ∃ w ω, Clock F f L T w ω := by
  obtain ⟨k,_,lo⟩ := exists_min_image univ (ratio u ∘ T) ⟨⟨0,pm⟩,mem_univ _⟩
  let a := ratio u (T k)
  have pa : 0 < a := ratio_pos u (s.pos k)
  have e (i) ⦃c b⦄ (v : F c b) :=
    product (s.pos i) pa (code v i) (s.nonzero le v (code v))
  refine ⟨weight f L u a,fun i => ratio u (T i)/a,far,?_,
    fun i => (one_le_div pa).mpr (lo i (mem_univ i)),e,?_⟩
  · intro c b v
    have z := e k v
    rw [show ratio u (T k)/a = 1 from div_self pa.ne',mul_one] at z
    exact at_minimum g (s.near k (fst v)) (s.near k (snd v)) (s.pos k) (s.size k) (far v) z
  · intro i c b h l p q r
    exact (code q i).sign.mp ((code p i).sign.mpr r)

variable {ω : Fin m → ℝ}

theorem Clock.restrict (c : Clock F f L T w ω) (t : Fin B ↪o Fin m)
    (sub : ∀ ⦃a b⦄, G a b → F a b) : Clock G f L (T ∘ t) w (ω ∘ t) :=
  ⟨fun _ _ e => c.far (sub e),fun _ _ e => c.later (sub e),
    fun _ => c.one _,fun _ _ _ e => c.scale _ (sub e),
    fun _ _ _ _ _ e g => c.sign _ (sub e) (sub g)⟩

end
end Voronoi.AngularScale
