import Voronoi.Exponent.AnnularUniform

/-!
# Contacts and secants of marked centers in a common chart

At two actual marks the maximal score difference is bounded below
by every earlier supporting gradient times the displacement and above
by every later one. Thus matching two roles controls a chord on a
secant even if each winner changes between the two marks.
-/

namespace Voronoi.Exponent

open Finset Nearest Height

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {S : Sample E χ} {N O T B : E} {i j : Finset S.label}
variable {x y : S.label} {K μ : ℝ}

namespace Nearest.Sample

variable (S) (s)

noncomputable def Y (i : Finset S.label) := s.chart (S.X i)
noncomputable def grad (i : Finset S.label) (x : S.label) := s.Q (S.L x) (S.Y s i)
noncomputable def res (i : Finset S.label) (x : S.label) := s.A (S.L x) (S.Y s i)

theorem grad_eq (i x) : S.grad s i x = s.dual (S.Q i x) := by
  rw [grad,Y,Scale.Q,s.physical_chart,Q]

theorem res_eq (i x) : S.res s i x = s.chart ((S.L x).residual (S.X i)) := by
  rw [res,Y,Scale.A,s.physical_chart]

theorem chart_score (i x) : s.f (S.L x) (S.Y s i) = (S.L x).score (S.X i)/s.D^2 := by
  rw [Y,Scale.f,s.physical_chart]

variable {S}

theorem chart_tie (hi : i ∈ S.M) (hx : x ∈ i) (hy : y ∈ i) :
    s.f (S.L x) (S.Y s i) = s.f (S.L y) (S.Y s i) := by
  rw [S.chart_score,S.chart_score,(S.s.mark _ hi).wins.tie hx hy]

theorem chord (hi : i ∈ S.M) (hx : x ∈ i) (hy : y ∈ i) :
    inner ℝ (S.grad s i x-S.grad s i y) (S.res s i x) =
      -‖s.P (S.grad s i x-S.grad s i y)‖^2/2 :=
  s.tie_dot _ _ (chart_tie s hi hx hy)

theorem chord_size (S : Sample E χ) (i x y) :
    ‖s.P (S.grad s i x-S.grad s i y)‖ = dist (S.Q i x) (S.Q i y)/s.D := by
  rw [grad_eq,grad_eq,← map_sub,Scale.scaled_norm,dist_eq_norm]

theorem supporting (hi : i ∈ S.M) (hx : x ∈ i) (j : Finset S.label) (y : S.label) :
    inner ℝ (S.Y s j-S.Y s i) (S.grad s j y) ≥
      s.f (S.L y) (S.Y s j)-s.f (S.L x) (S.Y s i) := by
  have a := Height.support (S.L y) (S.X j) (S.X i)
  rw [← neg_sub,inner_neg_left] at a
  rw [S.chart_score,S.chart_score,S.grad_eq,Y,Y,← map_sub,real_inner_comm,
    Scale.pairing,← sub_div,real_inner_comm,Q]
  exact div_le_div_of_nonneg_right
    (by linarith only [a,(S.s.mark _ hi).wins.win hx y] :
      (S.L y).score (S.X j)-(S.L x).score (S.X i) ≤ _) (sq_nonneg _)

theorem sandwich (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (hy : y ∈ j) :
    inner ℝ (S.Y s j-S.Y s i) (S.grad s i x) ≤
      inner ℝ (S.Y s j-S.Y s i) (S.grad s j y) := by
  have a := supporting s hj hy i x
  rw [← neg_sub (S.Y s j),inner_neg_left] at a
  linarith only [a,supporting s hi hx j y]

theorem chart_win {S : Sample E} {i : Finset S.label} {q : ℕ} (G : TestGraph S q) {e : G.edge}
    (h : S.Hit i (G.x e) (G.y e)) :
    Local.Both s G.A G.B (G.l e) (G.m e) (S.Y s i) := by
  have w := G.wins h
  have p := pow_pos s.pos 2
  have eq (b : Site E) : s.f b (S.Y s i) = b.score (S.X i)/s.D^2 := by
    rw [Y,Scale.f,s.physical_chart]
  refine ⟨by rw [eq,eq,w.tie],?_,?_⟩
  · intro j ne
    rw [eq,eq]
    exact div_lt_div_of_pos_right (w.left _ ne) p
  · intro j ne
    rw [eq,eq]
    exact div_lt_div_of_pos_right (w.right _ ne) p

end Nearest.Sample

namespace Local

/-- B centers the gradient boxes and may be arbitrarily large. -/
structure ContactBounds (S : Sample E χ) (s : Scale E) (B : E) (K : ℝ) (i : Finset S.label) :
    Prop where
  mem : i ∈ S.M
  big : 1 ≤ K
  query : ‖S.Y s i‖ ≤ K
  grad : ∀ x ∈ i, ‖S.grad s i x-B‖ ≤ K
  low : ∀ x ∈ i, 1/K ≤ ‖S.res s i x‖
  high : ∀ x ∈ i, ‖S.res s i x‖ ≤ K
  lines : ∀ x ∈ i, ‖s.v (S.L x)‖ ≤ K
  upright : s.D = 1 ∨ ∀ x ∈ i, 1/K ≤ |inner ℝ s.N (S.res s i x)|
  far : ∀ x ∈ i, ∃ y ∈ i, 1/K ≤ ‖s.P (S.grad s i x-S.grad s i y)‖

structure Matches (S : Sample E χ) (s : Scale E) (μ : ℝ) (i j : Finset S.label) : Prop where
  mem : j ∈ S.M
  near : ‖S.Y s j-S.Y s i‖ ≤ μ
  grad : ∀ x ∈ i, ∀ y ∈ j, S.color x = S.color y → ‖S.grad s j y-S.grad s i x‖ ≤ μ
  res : ∀ x ∈ i, ∀ y ∈ j, S.color x = S.color y → ‖S.res s j y-S.res s i x‖ ≤ μ

theorem Matches.upper (h : Matches S s μ i j) (hi : i ∈ S.M) (hx : x ∈ i) (hy : y ∈ i) :
    inner ℝ (S.Y s j-S.Y s i) (S.grad s i x-S.grad s i y) ≤ ‖S.Y s j-S.Y s i‖*μ := by
  obtain ⟨z,hz,eq⟩ := S.s.complete h.mem (S.color y)
  have m := Sample.sandwich s hi hx h.mem hz
  have n := (real_inner_le_norm (S.Y s j-S.Y s i) (S.grad s j z-S.grad s i y)).trans
    (mul_le_mul_of_nonneg_left (h.grad y hy z hz eq.symm) (norm_nonneg _))
  rw [inner_sub_right] at n ⊢
  linarith only [m,n]

theorem Matches.secant (h : Matches S s μ i j) (hi : i ∈ S.M) (hx : x ∈ i) (hy : y ∈ i) :
    |inner ℝ (S.Y s j-S.Y s i) (S.grad s i x-S.grad s i y)| ≤ ‖S.Y s j-S.Y s i‖*μ := by
  have a := h.upper hi hy hx
  rw [← neg_sub (S.grad s i x),inner_neg_right] at a
  exact abs_le.mpr ⟨by linarith only [a],h.upper hi hx hy⟩

end Local
end Voronoi.Exponent
