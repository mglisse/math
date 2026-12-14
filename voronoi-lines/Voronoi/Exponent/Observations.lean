import Voronoi.Exponent.CorrectDirection

/-!
# From a marked witness to reference data for every site of the graph
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R B : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {i j : Finset S.label} {x y : S.label}

variable {J : ℝ} {e : G.edge}

structure Precision (K J ε μ : ℝ) : Prop where
  pos : 0 < μ
  cap : μ ≤ ε
  small : ε ≤ 1
  bound : (2+K^2)*μ ≤ ε
  tilt : μ+2*((1+2*J)*μ) ≤ ε

theorem chart_precision (K : ℝ) (pj : 0 < J) (p : 0 < ε) (small : ε ≤ 1) :
    ∃ ξ, 0 < ξ ∧ ∀ {μ}, 0 < μ → μ ≤ ξ → Precision K J ε μ := by
  let ξ := min ε (min (ε/(2+K^2)) (ε/(3+4*J)))
  refine ⟨ξ,by unfold ξ; positivity,?_⟩
  intro μ pm h
  obtain ⟨a,u,v⟩ := (le_min_iff.mp h).imp_right le_min_iff.mp
  exact ⟨pm,a,small,by linarith only [(le_div_iff₀ (by positivity)).mp u],
    by linarith only [(le_div_iff₀ (by positivity)).mp v]⟩

theorem Fine.mono (fine : Fine A μ) (pm : 0 < μ) (le : μ ≤ ε) : Fine A ε := by
  have pk : 0 < κ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) fine.1) (sq_nonneg _)
  exact ⟨fine.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pm.le le 2) pk.le),
    fun k => (fine.2 k).trans le⟩

structure Observations (G : TestGraph S q) (s : Scale E) (i : Finset S.label) (T B : E)
    (K μ : ℝ) (A : Annuli n κ) : Prop where
  bounds : ContactBounds S s B K i
  unit : ‖T‖ = 1
  fine : Fine A μ
  start : ∀ e, ∃ j, S.Hit j (G.x e) (G.y e) ∧ ContactBounds S s B K j ∧
    Matches S s μ i j ∧ ‖S.Y s j-S.Y s i‖ ≤ A.core
  outer : ∀ k, ∀ e, ∃ j, S.Hit j (G.x e) (G.y e) ∧ Matches S s μ i j ∧
    ∃ t ∈ Icc (A.lo k) (A.hi k), Along (S.Y s i) T (S.Y s j) t μ

theorem Matches.at_base (w : Matches S s μ i j)
    (hv : ‖s.v (S.L y)‖ ≤ K) (hx : x ∈ i) (hy : y ∈ j) (color : S.color x = S.color y)
    (bnd : (2+K^2)*μ ≤ ε) :
    ‖s.Q (S.L y) (S.Y s i)-S.grad s i x‖ ≤ ε ∧
    ‖s.A (S.L y) (S.Y s i)-S.res s i x‖ ≤ ε := by
  have d := w.near
  rw [norm_sub_rev] at d
  have a := (gradient_change (S.Y s j) _ hv).trans
    (mul_le_mul_of_nonneg_left d (sq_nonneg K))
  have b := (residual_change (S.Y s j) _ hv).trans (mul_le_mul_of_nonneg_left d (by positivity))
  rw [add_sub_cancel] at a b
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (S.grad s j y) _).trans
      ((add_le_add a (w.grad _ hx _ hy color)).trans ?_)
    linarith only [bnd,(norm_nonneg _).trans d]
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (S.res s j y) _).trans
      ((add_le_add b (w.res _ hx _ hy color)).trans (by linarith only [bnd]))

namespace Observations

variable (w : Observations G s i T B K μ A)
include w

theorem left (hit : S.Hit i (G.x e) (G.y e)) (acc : Precision K J ε μ) (a : G.I) :
    ‖s.v (G.A a)‖ ≤ K ∧
    ‖s.Q (G.A a) (S.Y s i)-S.grad s i (G.x e)‖ ≤ ε ∧
    ‖s.A (G.A a) (S.Y s i)-S.res s i (G.x e)‖ ≤ ε := by
  obtain ⟨f,rfl⟩ := G.usedL a
  obtain ⟨j,h,c,t,_⟩ := w.start f
  have v := c.lines _ h.left
  exact ⟨v,t.at_base v hit.left h.left (G.left _ _) acc.bound⟩

theorem right (hit : S.Hit i (G.x e) (G.y e)) (acc : Precision K J ε μ) (a : G.J) :
    ‖s.v (G.B a)‖ ≤ K ∧
    ‖s.Q (G.B a) (S.Y s i)-S.grad s i (G.y e)‖ ≤ ε ∧
    ‖s.A (G.B a) (S.Y s i)-S.res s i (G.y e)‖ ≤ ε := by
  obtain ⟨f,rfl⟩ := G.usedR a
  obtain ⟨j,h,c,t,_⟩ := w.start f
  have v := c.lines _ h.right
  exact ⟨v,t.at_base v hit.right h.right (G.right _ _) acc.bound⟩

theorem plane (pn : 0 < n) (acc : Precision K J ε μ)
    (hx : x ∈ i) (hy : y ∈ i) (m : Margin K γ J)
    (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    ∃ U, ‖U‖ = 1 ∧ inner ℝ (S.grad s i x-S.grad s i y) U = 0 ∧
      ‖T-U‖ ≤ 2*((1+2*J)*μ) := by
  obtain ⟨a⟩ := G.ne
  obtain ⟨j,_,z,t,h,p⟩ := w.outer ⟨0,pn⟩ a
  have pj := w.bounds.pos.trans_le m.big
  have low := m.sep.trans (size.trans (s.contract _))
  have pm := (one_div_pos.mpr pj).trans_le low
  have d := p.slant w.unit ((A.lo_pos _).trans_le h.1) (acc.cap.trans acc.small) acc.pos pj low
    (z.secant w.bounds.mem hx hy)
  obtain ⟨U,unit,orth,close⟩ := correct w.unit (Frame.dir_unit pm)
    (by linarith only [acc.pos,acc.tilt,acc.small]) d
  refine ⟨U,unit,?_,close⟩
  rw [real_inner_comm,Frame.dir_eq pm,real_inner_smul_right,orth,mul_zero]

end Observations

namespace Observations

variable {S : Sample E} {G : TestGraph S q} {i : Finset S.label} {x y : S.label}
variable (w : Observations G s i T B K μ A)
include w

theorem annular : Annular s G (S.Y s i) T μ A := by
  constructor
  · intro a
    obtain ⟨j,h,_,_,p⟩ := w.start a
    exact ⟨_,p,Sample.chart_win s G h⟩
  · intro k a
    obtain ⟨j,h,_,t,ht,p⟩ := w.outer k a
    exact ⟨t,ht,_,p,Sample.chart_win s G h⟩

theorem exact_plane (pn : 0 < n) (acc : Precision K J ε μ)
    (hx : x ∈ i) (hy : y ∈ i) (m : Margin K γ J)
    (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    ∃ U, ‖U‖ = 1 ∧ inner ℝ (S.grad s i x-S.grad s i y) U = 0 ∧ Annular s G (S.Y s i) U ε A := by
  obtain ⟨U,unit,orth,close⟩ := w.plane pn acc hx hy m size
  exact ⟨U,unit,orth,w.annular.adjust close acc.tilt⟩

end Observations
end Voronoi.Exponent.Local
