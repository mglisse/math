import Voronoi.AngularScale.Terms

/-!
# Common powers of the slope and the sign of the offset comparison
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

abbrev Letter := Bool × Bool × Bool

structure Has (f : Frame E) (L : α → Site E) (t : ℝ) (u : Letter) (c b : α) : Prop where
  dir : peak f ((L b).u-(L c).u) t = coeff u.1 f ((L b).u-(L c).u)*factor u.1 t
  off : peak f ((L b).p-(L c).p) t = coeff u.2.1 f ((L b).p-(L c).p)*factor u.2.1 t
  sign : u.2.2 = true ↔ 0 < P f L t c b

theorem letter (f : Frame E) (L : α → Site E) (t : ℝ) (c b : α) :
    ∃ u, Has f L t u c b := by
  obtain ⟨d,r⟩ := greatest f ((L b).u-(L c).u) t
  obtain ⟨p,s⟩ := greatest f ((L b).p-(L c).p) t
  exact ⟨(d,p,decide (0 < P f L t c b)),r,s,decide_eq_true_iff⟩

theorem dif (f : Frame E) (L : α → Site E) (t : ℝ) (c b : α) :
    D f L t c b = statistic f L t b - statistic f L t c := inner_sub_left .. 

theorem Scene.positive (s : Scene F f L ε K θ H X) (cb : F c b) :
    0 < D f L θ c b := by rw [dif]; exact sub_pos.mpr (s.orient cb)

variable {u : Letter}

theorem Run.nonzero (s : Run F f L ε K T n) (le : n ≤ m) (cb : F c b)
    (code : ∀ i, Has f L (T i) u c b) :
    coeff u.1 f ((L b).u-(L c).u) ≠ 0 := by
  let t := Reach.takeFirst le
  let V : Finset α := {c,b}
  obtain ⟨k,H,X,ok⟩ := s.check t V (card_le_two.trans (by decide))
  have p := ok.positive (show induced F V c b from ⟨cb,by simp [V]⟩)
  have a := center_bound f ((L b).u-(L c).u) (s.pos (t k))
  intro e
  unfold D at p
  rw [(code _).dir,e,zero_mul,mul_zero,abs_of_pos p] at a
  exact p.not_ge a

def ratio (u : Letter) (t : ℝ) := factor u.2.1 t / factor u.1 t

theorem ratio_pos (u : Letter) (pt : 0 < t) : 0 < ratio u t :=
  div_pos (factor_pos _ pt) (factor_pos _ pt)

def weight (f : Frame E) (L : α → Site E) (u : Letter) (s : ℝ) (c b : α) :=
  (coeff u.2.1 f ((L b).p-(L c).p) / coeff u.1 f ((L b).u-(L c).u))*s

theorem product {s : ℝ} (pt : 0 < t) (ps : 0 < s) (a : Has f L t u c b)
    (ne : coeff u.1 f ((L b).u-(L c).u) ≠ 0) :
    (weight f L u s c b * (ratio u t/s)) * peak f ((L b).u-(L c).u) t =
      peak f ((L b).p-(L c).p) t := by
  rw [a.dir,a.off,weight,ratio]
  have z := factor_pos u.1 pt
  field_simp

end
end Voronoi.AngularScale
