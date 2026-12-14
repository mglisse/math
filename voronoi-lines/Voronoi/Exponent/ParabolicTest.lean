import Voronoi.Exponent.ParabolicMargins

/-!
# From a common horizontal interval to a degree-one vertex

This assembles (48)–(52) and the uniform short-arc test. The sites
are lines in the original metric. The two roles can be indexed
separately. The cut count is the remaining one-variable input.
-/

namespace Voronoi.Exponent.Mixed

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {u : Units E} {v e e₁ e₂ M : E} {c K J H G ξ δ p q σ μ Δ : ℝ}
variable {a : ℕ → ℝ} {n D : ℕ}

/-- The data for a role at the chosen horizontal scale. -/
structure Role (u : Units E) (A : α → Site E) (e : E) (p H K ξ δ : ℝ) : Prop where
  unit : ‖e‖ = 1
  hor : z u.s.N e = 0
  size : |p| ≤ K
  param : ∀ i, Nearby u.s.N e (A i) u.B H ξ
  level : ∀ i, |offset u.s.N H u.base (A i)-p| ≤ δ
  distinct : ∀ i j, i ≠ j → ∀ X, (A i).foot X ≠ (A j).foot X

structure Setting (u : Units E) (v : E) (G H c K ξ : ℝ) : Prop where
  ph : 0 < H
  scale : u.A = u.B^2/H
  cap : H/u.B ≤ ξ
  shift : |u.base|/u.B ≤ ξ
  flat : z u.s.N v = 0
  unit : ‖v‖ = 1
  lower : c ≤ G
  bound : |G| ≤ K

theorem Role.base_data (info : Role u A e p H K ξ δ) (atBase : Setting u v G H c K ξ)
    (bounds : Margins c K J) (small : ξ ≤ 1) (tiny : (K+2)*ξ ≤ 1)
    (precise : (K+6)*ξ+δ+(1+K)*ξ^2 ≤ μ)
    (pm : 0 < ‖M‖) (bm : ‖M‖ ≤ 2+2*K)
    (proj : c^4/2 ≤ |inner ℝ M (residual u.s.N v e G)|) :
    Base u.s (base u v G) (u.site ∘ A) (gradient u.s.N v e p)
      (residual u.s.N v e G) (Frame.direction M) J μ := by
  have lower := (atBase.lower.trans (le_abs_self G)).trans
    (lower_alt u.s.unit info.hor atBase.flat G)
  have size := residual_size u.s.unit info.unit atBase.unit atBase.bound
  refine ⟨bounds.height.trans lower,
    bounds.norm_angle pm (bounds.positive.trans_le lower) bm size proj,?_,?_,?_,?_⟩
  · intro i
    exact ((info.param i).tilt_bound atBase.scale).trans (by linarith only [small,bounds.two])
  · intro i
    refine ((info.param i).gradient atBase.ph atBase.scale atBase.unit atBase.flat
      atBase.bound tiny (info.level i)).trans ?_
    have k := bounds.upper
    exact (le_add_of_nonneg_right (by positivity)).trans precise
  · intro i
    exact ((info.param i).residual atBase.ph atBase.scale atBase.unit atBase.flat
      info.hor atBase.bound tiny (info.level i) atBase.cap atBase.shift info.size).trans precise
  · intro i j ne
    rw [← query_center u v G atBase.scale atBase.ph atBase.unit atBase.flat,
      Function.comp_apply,Function.comp_apply,Units.query,Scale.physical_chart,
      Units.site,Units.site,Site.inUnits_foot,Site.inUnits_foot,Site.moved,Site.moved]
    intro h
    have e := smul_right_injective E (inv_ne_zero u.pa.ne') h
    exact info.distinct i j ne _ (sub_left_inj.mp e)

variable [Fintype α] [Fintype β]

theorem parabolic_leaf (seed : Frame E)
    {V : Finset ι} {l : ι → α} {m : ι → β}
    (bounds : Margins c K J) (budget : Uniform J μ σ n a)
    (atBase : Setting u v G H c K ξ) (left : Role u A e₁ p H K ξ δ)
    (right : Role u B e₂ q H K ξ δ)
    (scale : 2*(p-q)*G = (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2)
    (sep : c^2 ≤ (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2)
    (small : ξ ≤ 1) (tiny : (K+2)*ξ ≤ 1)
    (precise : (K+6)*ξ+δ+(1+K)*ξ^2 ≤ μ) (curve : 2*ξ+4*Δ ≤ σ)
    (usedLeft : ∀ i, ∃ z ∈ V, l z = i) (usedRight : ∀ i, ∃ z ∈ V, m z = i)
    (wins : ∀ t ∈ Set.Icc u.B (2*u.B), ∀ z ∈ V,
      WindowWin A B (l z) (m z) u.s.N v t H G ξ Δ)
    (cuts : CutBound u.s (u.site ∘ A) (u.site ∘ B) V l m D)
    (many : D + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z) := by
  obtain ⟨r,k,d,η,ε,err,b⟩ := budget
  have wk := interval_to_arc (n := n) atBase.scale usedLeft usedRight wins curve b.list.pos b.list.unit
  have low := sep.trans (chord_lower atBase.unit atBase.flat e₁ e₂ p q)
  have pm := (sq_pos_of_pos bounds.positive).trans_le low
  have up := chord_upper u.s.unit left.unit right.unit atBase.unit left.size right.size
  obtain ⟨perp,lm,rm⟩ := margins u.s.unit atBase.unit left.unit right.unit
    atBase.flat left.hor right.hor scale sep
  obtain ⟨lo,hi,size⟩ := bounds.arc u.s.unit atBase.unit atBase.flat atBase.bound
  have unif : Uniform J μ σ n a := ⟨r,k,d,η,ε,err,b⟩
  exact unif.leaf seed wk
    (left.base_data atBase bounds small tiny precise pm up lm)
    (right.base_data atBase bounds small tiny precise pm up rm)
    (bounds.chord.trans low) perp lo hi size cuts many ne simple

end Voronoi.Exponent.Mixed
