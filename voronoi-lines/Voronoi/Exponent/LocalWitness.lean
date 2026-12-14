import Voronoi.Exponent.Runs

/-!
# Simultaneous local estimates directly from line witnesses

Each comparison comes with a pair of weak wins at the inner scale
and at the outer scales. They may occur at four different queries.
The signs and all geometric bounds refer directly to the lines.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T N : E} {i j : Site E}
variable {K a b d ξ η ε ε₁ : ℝ} {I : Set ℝ}

/-- The constants before looking at any comparison. -/
structure Accuracy (K ξ η ε ε₁ : ℝ) : Prop where
  big : 1 ≤ K
  err : 0 ≤ ξ
  ne : 0 ≤ η
  tiny : ξ ≤ 1
  bound : 48*K^3*ξ ≤ 1
  small : axisErr K ξ ≤ 1/2
  gradient : 2*(gradErr K ξ η + axisErr K ξ) ≤ ε
  center : 3*valErr K ξ ξ ≤ ε₁

theorem accuracy (big : 1 ≤ K) (pe : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
    ∀ ε₁ : ℝ, 0 < ε₁ → ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
      Accuracy K ξ η ε ε₁ := by
  obtain ⟨η₀,p,h⟩ := precision big pe
  refine ⟨η₀,p,fun η ne small ε₁ p₁ => ?_⟩
  obtain ⟨ξ₀,t,g⟩ := h η ne small ε₁ p₁
  refine ⟨ξ₀,t,fun ξ n l => ?_⟩
  obtain ⟨a,b,c,d,e⟩ := g ξ n l
  exact ⟨big,n,ne,a,b,c,d,e⟩

structure Inner (s : Scale E) (O N : E) (i j : Site E) (K ξ d : ℝ) : Prop where
  left : ‖s.v i‖ ≤ K
  right : ‖s.v j‖ ≤ K
  ai : Aligned N (s.A i O) K ξ
  aj : Aligned N (s.A j O) K ξ
  skew : i.foot (s.physical O) ≠ j.foot (s.physical O)
  plus : ∃ Z : E, ‖Z‖ ≤ d ∧ s.f j (O+Z) ≤ s.f i (O+Z)
  minus : ∃ Z : E, ‖Z‖ ≤ d ∧ s.f i (O+Z) ≤ s.f j (O+Z)

structure Outer (s : Scale E) (O N T : E) (i j : Site E) (K ξ d : ℝ)
    (I : Set ℝ) : Prop where
  span : ∀ t ∈ I, 0 < t ∧ t ≤ 1 ∧ d ≤ ξ*t
  plus : ∃ t ∈ I, ∃ Z, Tube N T K ξ Z ∧ s.f j (O+t • Z) ≤ s.f i (O+t • Z)
  minus : ∃ t ∈ I, ∃ Z, Tube N T K ξ Z ∧ s.f i (O+t • Z) ≤ s.f j (O+t • Z)

/-- Only the regime remains to be determined. The coefficients are
fixed independently of the outer annuli. -/
theorem Inner.prepare (h : Inner s O f.N i j K ξ d)
    (acc : Accuracy K ξ η ε ε₁) (dir : Transverse f T a b) (unit : ‖T‖ = 1)
    (margin : 1 ≤ K*a) :
    ∃ G : Quad E, ∀ I, Stable G ξ I → Outer s O f.N T i j K ξ d I →
      Estimate s f O T i j K η ε ε₁ I := by
  obtain ⟨G,geom,values,grads⟩ := realize s i j O acc.big acc.err h.left h.right h.ai h.aj h.skew
  obtain ⟨x,small,sx⟩ := h.minus
  obtain ⟨y,small',sy⟩ := h.plus
  have base := geom.inner_signs small small' (by rwa [values,sub_nonpos])
    (by rwa [values,sub_nonneg])
  refine ⟨G,fun I cut outer => ?_⟩
  have scales (t : ℝ) (ht : t ∈ I) : Radial G K ξ d t :=
    ⟨(outer.span t ht).1,(outer.span t ht).2.1,(norm_nonneg x).trans small,
      (outer.span t ht).2.2,acc.tiny,base⟩
  have signs : Signs G f.N T K ξ I := by
    obtain ⟨u,hu,X,tu,plus⟩ := outer.plus
    obtain ⟨v,hv,Y,tv,minus⟩ := outer.minus
    exact ⟨⟨u,hu,X,tu,by rwa [values,sub_nonneg]⟩,⟨v,hv,Y,tv,by rwa [values,sub_nonpos]⟩⟩
  have c := control geom dir unit margin acc.bound acc.tiny acc.small acc.ne scales cut signs
  exact (c.estimate values grads).weaken (fun t ht => (outer.span t ht).1)
    acc.gradient acc.center

variable {ι J : Type*} {S : Finset ι} {R : ι → Set ℝ}

theorem Candidates.estimates (h : Candidates S R ξ) {C : Finset ℝ} {A : Finset J}
    (many : C.card + A.card < S.card)
    (acc : Accuracy K ξ η ε ε₁) (dir : Transverse f T a b) (unit : ‖T‖ = 1)
    (margin : 1 ≤ K*a) (left right : J → Site E)
    (inner : ∀ k ∈ A, Inner s O f.N (left k) (right k) K ξ d)
    (outer : ∀ w ∈ S, ∀ k ∈ A, Outer s O f.N T (left k) (right k) K ξ d (R w)) :
    ∃ w ∈ S, (∀ x ∈ R w, x ∉ C) ∧
      ∀ k ∈ A, Estimate s f O T (left k) (right k) K η ε ε₁ (R w) := by
  apply select_run many h.disj
  intro k hk u hu v hv fail fail'
  obtain ⟨G,good⟩ := (inner k hk).prepare acc dir unit margin
  by_contra ne
  rcases h.gap u hu v hv ne with b|b
  · rcases b.stable h.pos G with h₁|h₂
    · exact fail (good _ h₁ (outer _ hu k hk))
    · exact fail' (good _ h₂ (outer _ hv k hk))
  · rcases b.stable h.pos G with h₁|h₂
    · exact fail' (good _ h₁ (outer _ hv k hk))
    · exact fail (good _ h₂ (outer _ hu k hk))

end Voronoi.Exponent.Local
