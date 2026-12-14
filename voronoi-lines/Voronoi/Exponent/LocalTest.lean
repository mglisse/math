import Voronoi.Exponent.LocalWins

/-!
# The local close test on an arbitrary bounded graph

Inputs consist of actual geometric inequalities, weak inner wins,
strict edge wins on the outer annuli and a bound on the number of
one-dimensional cuts. All comparisons are constructed after choosing
the tested graph. The conclusion is the same minor exclusion used
by the global orientation theorem.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α ι : Type*} {S : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : Scale E} {f : Frame E} {O T : E} {i j : α}
variable {K a b d ξ η ε θ γ : ℝ} {dir : Transverse f T a b}
variable {W : Finset ι} {R : ι → Set ℝ} {C : Finset ℝ}

/-- The sizes of the box and comparison errors depend only on K
and a uniform lower bound for the length of the projected axis. -/
theorem close_constants (big : 1 ≤ K) (pg : 0 < γ) :
    ∃ ε η r : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 4*ε ≤ γ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < r ∧
      ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ r → Accuracy K ξ η ε (η/32) ∧ ξ ≤ η/8 ∧
        ∀ θ : ℝ, θ ≤ r → 2*(ξ+3*(1+K^2)*θ) ≤ 1/(4*K^2) := by
  let ε := min (1/8) (γ/4)
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨η₀,p,h⟩ := accuracy big pe
  let η := min η₀ 1
  have pn : 0 < η := by unfold η; positivity
  obtain ⟨r₀,pr,g⟩ := h η pn.le (min_le_left _ _) (η/32) (by positivity)
  have pk := zero_lt_one.trans_le big
  let r := min (min r₀ (η/8)) (1/(8*K^2*(4+3*K^2)))
  have pt : 0 < r := by unfold r; positivity
  refine ⟨ε,η,r,pe,min_le_left _ _,?_,pn,min_le_right _ _,pt,?_⟩
  · linarith only [show ε ≤ γ/4 from min_le_right _ _]
  intro ξ n l
  have u := l.trans (min_le_left _ _)
  refine ⟨g ξ n (u.trans (min_le_left _ _)),u.trans (min_le_right _ _),?_⟩
  intro θ t
  have scale : 2*(r+3*(1+K^2)*r) ≤ 1/(4*K^2) := by
    have e : r ≤ 1/(8*K^2*(4+3*K^2)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at e ⊢
    linarith only [e]
  linarith only [scale,l,mul_le_mul_of_nonneg_left t (show 0 ≤ 1+K^2 by positivity)]

/-- A list of widely separated candidate spans. The centers θ can
be chosen arbitrarily inside them with the indicated margins. -/
structure Trials (s : Scale E) (O : E) (dir : Transverse f T a b) (S : α → Site E)
    (V : Finset α) (G : α → α → Prop) (K d ξ η ε : ℝ) (W : Finset ι)
    (R : ι → Set ℝ) (C : Finset ℝ) : Prop where
  unit : ‖T‖ = 1
  transverse : 1 ≤ K*a
  width : 0 < η
  tiny : η ≤ 1
  small : ε ≤ 1/8
  margin : 4*ε ≤ ‖s.P f.e‖
  acc : Accuracy K ξ η ε (η/32)
  narrow : ξ ≤ η/8
  bound : ∀ i ∈ V, ‖s.v (S i)‖ ≤ K
  aligned : ∀ i ∈ V, Aligned f.N (s.A (S i) O) K ξ
  skew : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
    (S i).foot (s.physical O) ≠ (S j).foot (s.physical O)
  angles : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
    -1 < inner ℝ (S i).u (S j).u ∧ inner ℝ (S i).u (S j).u < 1
  inner : ∀ i ∈ V, ∃ Z : E, ‖Z‖ ≤ d ∧ ∀ j ∈ V, s.f (S j) (O+Z) ≤ s.f (S i) (O+Z)
  candidates : Candidates W R ξ
  many : C.card + V.card^2 < W.card
  center : ∀ w ∈ W, ∃ θ : ℝ, 0 < θ ∧ Icc (θ-θ/2) (θ+θ/2) ⊆ R w ∧
    2*(ξ+3*(1+K^2)*θ) ≤ 1/(4*K^2)
  outer : ∀ w ∈ W, Trial s f O T S V G ξ d (R w)
  cuts : Cuts s f O T S V G ξ W R C

namespace Trials

variable (h : Trials s O dir S V G K d ξ η ε W R C)
include h

theorem pair (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    Inner s O f.N (S i) (S j) K ξ d := by
  obtain ⟨X,hx,wi⟩ := h.inner _ hi
  obtain ⟨Y,hy,wj⟩ := h.inner _ hj
  exact ⟨h.bound _ hi,h.bound _ hj,h.aligned _ hi,h.aligned _ hj,h.skew _ hi _ hj ne,
    ⟨X,hx,wi _ hj⟩,⟨Y,hy,wj _ hi⟩⟩

theorem choose (active : Layers.Active G V) :
    ∃ w ∈ W, (∀ t ∈ R w, t ∉ C) ∧ ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      Estimate s f O T (S i) (S j) K η ε (η/32) (R w) := by
  classical
  let A := (V ×ˢ V).filter fun z => z.1 ≠ z.2
  have many : C.card + A.card < W.card := by
    have a : A.card ≤ V.card^2 := (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_product,pow_two])
    exact (Nat.add_le_add_left a _).trans_lt h.many
  have mem (k : α × α) : k ∈ A ↔ (k.1 ∈ V ∧ k.2 ∈ V) ∧ k.1 ≠ k.2 := by simp [A]
  have first (k : α × α) (hk : k ∈ A) : Inner s O f.N (S k.1) (S k.2) K ξ d := by
    obtain ⟨⟨i,j⟩,ne⟩ := (mem k).mp hk
    exact h.pair i j ne
  have last (w : ι) (hw : w ∈ W) (k : α × α) (hk : k ∈ A) :
      Outer s O f.N T (S k.1) (S k.2) K ξ d (R w) := by
    obtain ⟨⟨i,j⟩,_⟩ := (mem k).mp hk
    exact (h.outer w hw).outer active (h.acc.tiny.trans h.acc.big) i j
  obtain ⟨w,hw,free,good⟩ := h.candidates.estimates many h.acc dir h.unit h.transverse
    (fun z => S z.1) (fun z => S z.2) first last
  exact ⟨w,hw,free,fun i hi j hj ne => good (i,j) ((mem _).mpr ⟨⟨hi,hj⟩,ne⟩)⟩

theorem order (active : Layers.Active G V) :
    ∃ p : α → ℝ, InjOn p (V : Set α) ∧ NoAlternation G V p := by
  obtain ⟨w,hw,free,good⟩ := h.choose active
  obtain ⟨θ,pt,interval,error⟩ := h.center w hw
  have close : Close s O dir S V θ K ξ η ε (R w) :=
    ⟨h.acc.big,h.unit,h.transverse,pt,h.width,h.tiny,h.small,h.margin,error,interval,
      h.aligned,h.bound,good⟩
  apply close.order
  refine ⟨h.angles,?_⟩
  intro i hi j hj ij
  obtain ⟨g,c,hit⟩ := h.cuts w hw free i hi j hj ij ((h.outer w hw).hit i hi j hj ij)
  exact ⟨g,c.mono interval,fun t ht =>
    (hit t (interval ht)).box dir pt h.width h.narrow ht⟩

end Trials

/-- All geometric constants and the choice of reference point can
depend on the bounded graph. -/
theorem trials_exclusion [DecidableEq α] {q : ℕ} (S : α → Site E) (simple : Layers.Simple G)
    (tests : ∀ U ⊆ V, U.card ≤ 9*q+6 → Layers.Active G U →
      ∃ (s : Scale E) (f : Frame E) (O T : E) (a b : ℝ) (dir : Transverse f T a b)
        (K d ξ η ε : ℝ) (W : Finset ℕ) (R : ℕ → Set ℝ) (C : Finset ℝ),
        Trials s O dir S U G K d ξ η ε W R C) :
    ¬ Layers.Model G V q := by
  apply Layers.active_exclusion simple
  intro U sub size active
  obtain ⟨s,f,O,T,a,b,dir,K,d,ξ,η,ε,W,R,C,h⟩ := tests _ sub size active
  exact h.order active

end Voronoi.Exponent.Local
