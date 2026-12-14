import Voronoi.AngularScale.Scene

/-!
# Preserving the test on smaller graphs and sublists
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

theorem live.mono (e : live G i) (sub : ∀ ⦃a b⦄, G a b → F a b) : live F i := by
  obtain ⟨j,u⟩ := e
  exact ⟨j,u.imp (fun g => sub g) fun g => sub g⟩

theorem Scene.sub (s : Scene F f L ε K θ H X)
    (sub : ∀ ⦃a b⦄, G a b → F a b) : Scene G f L ε K θ H X := by
  refine ⟨s.pos,s.size,fun _ _ i j => s.inj (i.mono sub) (j.mono sub),
    fun _ _ e => s.orient (sub e),fun _ i => s.near (i.mono sub),
    fun _ _ i j => s.dir (i.mono sub) (j.mono sub),
    fun _ _ i j => s.off (i.mono sub) (j.mono sub),?_,
    fun _ _ _ _ _ e g => s.middle (sub e) (sub g),
    fun _ _ _ _ e g => s.apart (sub e) (sub g)⟩
  intro a b e
  have v := s.center (sub e)
  exact ⟨v.pos,v.width,v.off₁,v.off₂,v.tie,fun _ hi => v.wins (hi.mono sub)⟩

theorem Run.restrict (s : Run F f L ε K T n) (t : Fin B ↪o Fin m)
    (sub : ∀ ⦃a b⦄, G a b → F a b) : Run G f L ε K (T ∘ t) n := by
  refine ⟨fun _ => s.pos _,fun _ => s.size _,s.inc.comp t.monotone,
    fun k _ i => s.near (t k) (i.mono sub),fun k _ _ e => s.orient (t k) (sub e),?_⟩
  intro u V small
  obtain ⟨k,H,X,ok⟩ := s.check (u.trans t) V small
  exact ⟨k,H,X,ok.sub fun _ _ g => ⟨sub g.1,g.2⟩⟩

theorem Run.affine (s : Run F f L ε K T n) :
    AffineOrder (fun k => statistic f L (T k)) := by
  intro i j k l r a b u v
  simp only [statistic,Frame.dotV,zero_mul,add_zero] at u v ⊢
  rcases le_total (inner ℝ (L a).u f.T) (inner ℝ (L b).u f.T) with e|e
  · linarith only [u,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (s.inc l))]
  · linarith only [v,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (s.inc r))]

theorem Scene.strict (s : Scene F f L ε K θ H X) (mi : live F i) (mj : live F j)
    (ne : i ≠ j) (le : statistic f L θ i ≤ statistic f L θ j) :
    statistic f L θ i < statistic f L θ j :=
  le.lt_of_ne (fun e => ne (s.inj mi mj e))

end
end Voronoi.AngularScale
