import Voronoi.Exponent.AnnularSeparated

/-!
# Uniform local tests with a single error parameter

A sufficiently small tolerance scales the direction error, the
largest radius, the reciprocal gaps, and all the errors at the base.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n m D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {α : Type} {F : α → Site E}

theorem Samples.pr (l : Samples m ξ δ γ K r σ a) (p : 0 < K) : 0 < r :=
  (mul_pos (by norm_num : (0:ℝ) < 2) (mul_pos (l.pos 0) p)).trans_le (l.radius 0)

theorem Annular.grow (w : Annular s G O T μ A) (le : μ ≤ δ) : Annular s G O T δ A := by
  refine ⟨w.start,?_⟩
  intro k e
  obtain ⟨t,h,X,dir,win⟩ := w.outer k e
  exact ⟨t,h,X,le_trans dir (mul_le_mul_of_nonneg_right le
    ((A.lo_pos k).trans_le h.1).le),win⟩

theorem Base.grow (p : Base s O F Q R T K ξ) (le : ξ ≤ μ) : Base s O F Q R T K μ :=
  ⟨p.depth,p.angle,p.bound,fun i => (p.gradient i).trans le,fun i => (p.residual i).trans le,p.skew⟩

def Fine (A : Annuli n κ) (ε : ℝ) :=
  8 ≤ ε^2*κ ∧ ∀ k, 2*A.hi k ≤ ε

theorem Fine.grow (p : Fine A ε) (pos : 0 < ε) (l : ε ≤ ξ) (tiny : ξ ≤ 1) (le : ε ≤ r) :
    A.Fits ξ r := by
  have k : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) p.1) (sq_nonneg _)
  exact ⟨pos.trans_le l,tiny,p.1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pos.le l 2) k.le),fun i => (p.2 i).trans le⟩

structure CloseTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n : ℕ) (K γ ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  order : ∀ {S : Sample E} {G : TestGraph S q} {s : Scale E} {O T : E} {κ : ℝ} {A : Annuli n κ},
    Annular s G O T ε A → Fine A ε → ∀ {f : Frame E} {u b : ℝ}, Transverse f T u b →
    ‖T‖ = 1 → 1/K ≤ u → γ ≤ ‖s.P f.e‖ → (∀ i, ‖s.v (G.sites i)‖ ≤ K) →
    (∀ i, Aligned f.N (s.A (G.sites i) O) K ε) → G.Ordered

structure FarTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n : ℕ) (K ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  leaf : ∀ {S : Sample E} {G : TestGraph S q} {s : Scale E} {O T : E} {κ : ℝ} {A : Annuli n κ},
    Annular s G O T ε A → Fine A ε → ∀ {Q P R U : E},
    Base s O G.A Q P (Frame.direction (Q-R)) K ε →
    Base s O G.B R U (Frame.direction (Q-R)) K ε →
    1/K ≤ ‖Q-R‖ → inner ℝ (Q-R) T = 0 → ‖T‖ = 1 → G.Leaf

theorem AnnularCuts.close_test (cuts : AnnularCuts E q D) (big : 1 ≤ K) (pg : 0 < γ) :
    ∃ ε, CloseTest E q (Tall.count q D) K γ ε := by
  obtain ⟨a,ξ,σ,px,_,_,_,δ,r,η,e,b⟩ := close_uniform 1 big pg
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  let ε := min ξ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ ξ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,x.trans b.list.tiny,?_⟩
  intro S G s O T κ A w fine f v t dir unit margin axis bound align
  refine (w.grow u).order (fine.grow p x b.list.tiny y) b dir unit margin axis bound ?_
    cuts (Tall.many G D)
  intro i
  obtain ⟨v,h,close⟩ := align i
  exact ⟨v,h,close.trans x⟩

theorem AnnularCuts.far_test (cuts : AnnularCuts E q D) (seed : Frame E) (big : 1 ≤ K) :
    ∃ ε, FarTest E q (Tall.count q D) K ε := by
  obtain ⟨a,μ,σ,r,ξ,δ,η,e,d,b⟩ := budget_exists 1 big
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  have pm := b.pm
  let ε := min μ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ μ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,y.trans b.limit,?_⟩
  intro S G s O T κ A w fine Q P R U l t size perp unit
  exact (w.grow u).separated (fine.grow p (u.trans b.target) b.list.tiny y) seed
    (l.grow x) (t.grow x) b cuts
    (lt_of_le_of_lt (Nat.add_le_add_left (by
      linarith only [Nat.zero_le (Fintype.card G.I * Fintype.card G.J)]) _) (Tall.many G D))
    size perp unit

end Voronoi.Exponent.Local
