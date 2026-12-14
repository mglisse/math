import Voronoi.Exponent.Observations

/-!
# Uniform local test in the query chart

The tolerance for the close case fixes the threshold for separation.
The far case then fixes the final mesh size.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R B : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {i j : Finset S.label} {x y : S.label}

variable {J : ℝ} {e : G.edge}

namespace Observations

variable (w : Observations G s i T B K μ A)
include w

theorem separated (hit : S.Hit i (G.x e) (G.y e)) (pn : 0 < n)
    (test : FarTest E q n J ε) (acc : Precision K J ε μ)
    (m : Margin K γ J) (size : γ ≤ ‖s.P (S.grad s i (G.x e)-S.grad s i (G.y e))‖) :
    G.Leaf := by
  obtain ⟨U,unit,orth,ann⟩ := w.exact_plane pn acc hit.left hit.right m size
  have large := one_div_le_one_div_of_le w.bounds.pos m.big
  have a := w.left hit acc
  have b := w.right hit acc
  exact test.leaf ann (w.fine.mono acc.pos acc.cap)
    ⟨large.trans (w.bounds.low _ hit.left),w.bounds.angle hit.left hit.right m size,
     fun j => (a j).1.trans m.big,fun j => (a j).2.1,fun j => (a j).2.2,
     fun _ _ h => G.left_feet _ _ h _⟩
    ⟨large.trans (w.bounds.low _ hit.right),w.bounds.angle_right hit.left hit.right m size,
     fun j => (b j).1.trans m.big,fun j => (b j).2.1,fun j => (b j).2.2,
     fun _ _ h => G.right_feet _ _ h _⟩
    (m.sep.trans (size.trans (s.contract _))) orth unit

theorem close (seed : Frame E) (hit : S.Hit i (G.x e) (G.y e)) (pn : 0 < n)
    (test : CloseTest E q n J (1/(2*K^2)) ε) (acc : Precision K J (ε/2) μ)
    (m : Margin K (1/K) J) (size : ‖s.P (S.grad s i (G.x e)-S.grad s i (G.y e))‖ ≤ ε/2) :
    G.Ordered := by
  obtain ⟨y,hy,far⟩ := w.bounds.far _ hit.left
  obtain ⟨U,unit,orth,ann⟩ := w.exact_plane pn acc hit.left hy m far
  have pj := w.bounds.pos.trans_le m.big
  have pm := (one_div_pos.mpr pj).trans_le (m.sep.trans (far.trans (s.contract _)))
  have pr := w.bounds.res_pos hit.left
  have a := w.bounds.angle hit.left hy m far
  rw [real_inner_comm] at a
  have perp : inner ℝ U (Frame.direction (S.grad s i (G.x e)-S.grad s i y)) = 0 := by
    rw [Frame.direction,real_inner_smul_right,real_inner_comm,orth,mul_zero]
  obtain ⟨f,u,b,eq,_,dir,angle⟩ := seed.separated_axes (Frame.dir_unit pr) unit perp
    (lt_of_lt_of_le (by positivity) a) 0
  rw [Frame.dir_unit pm,mul_one] at angle
  have le := half_le_self test.pos.le
  refine test.order (ann.grow le) (w.fine.mono acc.pos (acc.cap.trans le)) dir unit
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

end Observations

structure ChartTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n : ℕ) (K μ : ℝ) : Prop where
  pos : 0 < μ
  small : μ ≤ 1
  apply : ∀ {S : Sample E} {G : TestGraph S q} {s : Scale E} {i : Finset S.label}
    {T B : E} {κ : ℝ} {A : Annuli n κ} {e : G.edge},
    Observations G s i T B K μ A → S.Hit i (G.x e) (G.y e) → G.Outcome

theorem AnnularCuts.chart_test (cuts : AnnularCuts E q D) (seed : Frame E) (big : 1 ≤ K) :
    ∃ μ, ChartTest E q (Tall.count q D) K μ := by
  have pk := zero_lt_one.trans_le big
  obtain ⟨J,c⟩ := margin K pk (one_div_pos.mpr pk)
  obtain ⟨ε,t⟩ := cuts.close_test (big.trans c.big) (show 0 < 1/(2*K^2) by positivity)
  obtain ⟨L,f⟩ := margin K pk (half_pos t.pos)
  obtain ⟨δ,u⟩ := cuts.far_test seed (big.trans f.big)
  obtain ⟨ξ,px,a⟩ := chart_precision K (pk.trans_le c.big) (half_pos t.pos)
    ((half_le_self t.pos.le).trans t.small)
  obtain ⟨η,py,b⟩ := chart_precision K (pk.trans_le f.big) u.pos u.small
  have p := lt_min px py
  have ac := a p (min_le_left _ _)
  have af := b p (min_le_right _ _)
  have pn : 0 < Tall.count q D := Nat.succ_pos _
  refine ⟨_,p,af.cap.trans u.small,?_⟩
  intro S G s i T B κ A e w hit
  rcases le_total ‖s.P (S.grad s i (G.x e)-S.grad s i (G.y e))‖ (ε/2) with h|h
  · exact .inl (w.close seed hit pn t ac c h)
  · exact .inr (w.separated hit pn u af f h)

end Voronoi.Exponent.Local
