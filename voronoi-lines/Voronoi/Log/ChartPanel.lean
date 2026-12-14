import Voronoi.Log.FixedFar
import Voronoi.Exponent.OneChart

/-!
# A shared query chart for all five-edge tests using a fixed auxiliary occurrence
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ} {D : ℕ}
variable {s : Scale E} {O T P U Q R B : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : TestGraph S q → Prop}
variable {i j : Finset S.label} {x y : S.label} {J : ℝ}

namespace Chart

def View (s : Scale E) (i : Finset S.label) (x y : S.label) (T B : E) (K μ : ℝ)
    (A : Annuli n κ) (G : TestGraph S q) :=
  Observations G s i T B K μ A ∧ Has G x y

theorem common_plane (w : Observations G s i T B K μ A) (pn : 0 < n) (acc : Precision K J ε μ)
    (hx : x ∈ i) (hy : y ∈ i) (m : Margin K γ J)
    (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    ∃ U, ‖U‖ = 1 ∧ inner ℝ (S.grad s i x-S.grad s i y) U = 0 ∧
      ∀ G' : TestGraph S q, Observations G' s i T B K μ A → Annular s G' (S.Y s i) U ε A := by
  obtain ⟨a⟩ := G.ne
  obtain ⟨j,_,z,t,h,p⟩ := w.outer ⟨0,pn⟩ a
  have pj := w.bounds.pos.trans_le m.big
  have low := m.sep.trans (size.trans (s.contract _))
  have pm := (one_div_pos.mpr pj).trans_le low
  have d := p.slant w.unit ((A.lo_pos _).trans_le h.1) (acc.cap.trans acc.small) acc.pos pj low
    (z.secant w.bounds.mem hx hy)
  obtain ⟨U,unit,orth,close⟩ := correct w.unit (Frame.dir_unit pm)
    (by linarith only [acc.pos,acc.tilt,acc.small]) d
  refine ⟨U,unit,?_,fun _ v => v.annular.adjust close acc.tilt⟩
  rw [real_inner_comm,Frame.dir_eq pm,real_inner_smul_right,orth,mul_zero]

theorem separated (seed : Frame E) (hit : S.Hit i x y) (pn : 0 < n)
    (test : Distant.FarTest E q D J ε) (acc : Precision K J ε μ)
    (m : Margin K γ J) (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    Panel (View (q:=q) s i x y T B K μ A) (Fin n) (defects q D) := by
  refine Panel.nonempty ?_
  rintro G ⟨w,_⟩
  obtain ⟨U,unit,orth,ann⟩ := common_plane w pn acc hit.left hit.right m size
  have large := one_div_le_one_div_of_le w.bounds.pos m.big
  have rs := m.sep.trans (size.trans (s.contract _))
  have pf := (one_div_pos.mpr (w.bounds.pos.trans_le m.big)).trans_le rs
  have p : inner ℝ (Frame.direction (S.grad s i x-S.grad s i y)) U = 0 := by
    rw [Frame.direction,real_inner_smul_left,orth,mul_zero]
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes (Frame.dir_unit pf) unit p 0
  subst U
  refine ⟨fun k => slope s g (S.Y s i) g.T (A.lo k) ∘ S.L,
    fun k => slope s g (S.Y s i) g.T (A.lo k) ∘ S.L,?_⟩
  rintro G ⟨w,e,rfl,rfl⟩
  have a := w.left hit acc
  have b := w.right hit acc
  exact test.block (ann _ w) (w.fine.mono acc.pos acc.cap)
    ⟨large.trans (w.bounds.low _ hit.left),by rw [gn]; exact w.bounds.angle hit.left hit.right m size,
     fun j => (a j).1.trans m.big,fun j => (a j).2.1,fun j => (a j).2.2,
     fun _ _ h => G.left_feet _ _ h _⟩
    ⟨large.trans (w.bounds.low _ hit.right),by rw [gn]; exact w.bounds.angle_right hit.left hit.right m size,
     fun j => (b j).1.trans m.big,fun j => (b j).2.1,fun j => (b j).2.2,
     fun _ _ h => G.right_feet _ _ h _⟩
    rs (by rw [gn,← Frame.dir_eq pf])

theorem close (seed : Frame E) (hit : S.Hit i x y) (pn : 0 < n)
    (test : Tight.CloseTest E q D J (1/(2*K^2)) ε) (acc : Precision K J (ε/2) μ)
    (m : Margin K (1/K) J) (size : ‖s.P (S.grad s i x-S.grad s i y)‖ ≤ ε/2) :
    Panel (View (q:=q) s i x y T B K μ A) (Fin n) (defects q D) := by
  refine Panel.nonempty ?_
  rintro G ⟨w,_⟩
  obtain ⟨z,hy,far⟩ := w.bounds.far _ hit.left
  obtain ⟨U,unit,orth,ann⟩ := common_plane w pn acc hit.left hy m far
  have pj := w.bounds.pos.trans_le m.big
  have pm := (one_div_pos.mpr pj).trans_le (m.sep.trans (far.trans (s.contract _)))
  have pr := w.bounds.res_pos hit.left
  have a := w.bounds.angle hit.left hy m far
  rw [real_inner_comm] at a
  have perp : inner ℝ U (Frame.direction (S.grad s i x-S.grad s i z)) = 0 := by
    rw [Frame.direction,real_inner_smul_right,real_inner_comm,orth,mul_zero]
  obtain ⟨f,u,b,eq,_,dir,angle⟩ := seed.separated_axes (Frame.dir_unit pr) unit perp
    (lt_of_lt_of_le (by positivity) a) 0
  rw [Frame.dir_unit pm,mul_one] at angle
  have le := half_le_self test.pos.le
  refine ⟨fun k => slope s f (S.Y s i) U (A.lo k) ∘ S.L,
    fun k => slope s f (S.Y s i) U (A.lo k) ∘ S.L,?_⟩
  rintro G ⟨w,e,rfl,rfl⟩
  refine test.order ((ann _ w).grow le) (w.fine.mono acc.pos (acc.cap.trans le)) dir unit
    (by rw [div_eq_mul_inv] at a ⊢; linarith only [a,angle]) (w.bounds.transverse hit.left f.norme (eq ▸ f.eN)) ?_ ?_
  · rintro (j|j)
    · exact (w.left hit acc j).1.trans m.big
    · exact (w.right hit acc j).1.trans m.big
  · intro j
    refine ⟨‖S.res s i (G.x e)‖,?_,?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ pj).mp (m.sep.trans (w.bounds.low _ hit.left))
    rw [eq,← Frame.dir_eq pr]
    cases j with
    | inl z => exact (w.left hit acc z).2.2.trans le
    | inr z =>
      have d := (res_change _ _ _ _ _).trans size
      rw [norm_sub_rev] at d
      exact (norm_sub_le_norm_sub_add_norm_sub _ (S.res s i (G.y e)) _).trans
        ((add_le_add (w.right hit acc z).2.2 d).trans (by linarith))

structure Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q D : ℕ) (K μ : ℝ) : Prop where
  pos : 0 < μ
  small : μ ≤ 1
  apply : ∀ {S : Sample E} {s : Scale E} {i : Finset S.label}
    {T B : E} {κ : ℝ} {n : ℕ} {A : Annuli n κ} {x y : S.label}, 0 < n → S.Hit i x y →
      Panel (View (q:=q) s i x y T B K μ A) (Fin n) (defects q D)

theorem uniform (cuts : AnnularCuts E q D) (seed : Frame E) (big : 1 ≤ K) :
    ∃ μ, Test E q D K μ := by
  have pk := zero_lt_one.trans_le big
  obtain ⟨J,c⟩ := margin K pk (one_div_pos.mpr pk)
  obtain ⟨ε,t⟩ := Tight.uniform cuts (big.trans c.big) (show 0 < 1/(2*K^2) by positivity)
  obtain ⟨L,f⟩ := margin K pk (half_pos t.pos)
  obtain ⟨δ,u⟩ := Distant.uniform cuts (big.trans f.big)
  obtain ⟨ξ,px,a⟩ := chart_precision K (pk.trans_le c.big) (half_pos t.pos)
    ((half_le_self t.pos.le).trans t.small)
  obtain ⟨η,py,b⟩ := chart_precision K (pk.trans_le f.big) u.pos u.small
  have p := lt_min px py
  have ac := a p (min_le_left _ _)
  have af := b p (min_le_right _ _)
  refine ⟨_,p,af.cap.trans u.small,?_⟩
  intro S s i T B κ n A x y pn hit
  rcases le_total ‖s.P (S.grad s i x-S.grad s i y)‖ (ε/2) with h|h
  · exact close seed hit pn t ac c h
  · exact separated seed hit pn u af f h

end Chart

end Voronoi.Log
