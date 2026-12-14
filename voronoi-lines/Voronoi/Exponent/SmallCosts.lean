import Voronoi.Exponent.CostEstimates

/-!
# Two labels small relative to the annulus

The tie equates the squared norms up to a small multiple of the
squared horizontal scale. A single flag chooses between an angular
witness and a lifted witness.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ : ℝ} {A : Annuli n κ}

theorem difference (hit : S.Hit i x y) (a : Controlled N (S.L x) d)
    (b : Controlled N (S.L y) d) (pr : d ≤ r) (hor : ‖S.W N i‖ ≤ 2*r)
    (alt : |S.Z N i| ≤ 3) : ‖S.Q i y‖^2 ≤ ‖S.Q i x‖^2 + 400*d*r := by
  have p := (norm_nonneg _).trans a.base
  have f : ‖(S.L x).p-(S.L y).p‖ ≤ 2*d :=
    (norm_sub_le _ _).trans ((add_le_add a.base b.base).trans_eq (two_mul d).symm)
  have g : |z N (S.L x).p-z N (S.L y).p| ≤ 60*d^2 :=
    (abs_sub _ _).trans (by linarith only [a.alt,b.alt])
  have t := (real_inner_le_norm (S.W N i) _).trans
    (mul_le_mul hor f (norm_nonneg _) ((norm_nonneg _).trans hor))
  have h := mul_le_mul alt g (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith only [Sample.tie_norm hit N,t,(abs_le.mp h).2,sq_nonneg ‖(S.L x).p‖,
    pow_le_pow_left₀ (norm_nonneg _) b.base 2,mul_le_mul_of_nonneg_left pr p,
    sq_nonneg d]

theorem Node.window (u : Node S N) (i) (p : ‖u.O‖ ≤ u.radius i/2) :
    u.radius i/2 ≤ ‖S.W N i‖ ∧ ‖S.W N i‖ ≤ 2*u.radius i := by
  have w : u.radius i ≤ ‖S.W N i‖+‖u.O‖ := norm_sub_le _ _
  exact ⟨by linarith only [w,p],by linarith only [u.horizontal i,p,norm_nonneg u.O]⟩

theorem limit (pd : 0 < δ) (pr : 0 < r) (small : 10000*d ≤ δ^2*r)
    {x y : ℝ} (px : 0 ≤ x) (h : y^2 ≤ x^2 + 400*d*r) (low : δ*r/2 < y) :
    δ*r/4 ≤ x := by
  apply le_of_sq_le_sq _ px
  linarith only [h,pow_le_pow_left₀ (by positivity) low.le 2,mul_le_mul_of_nonneg_right small pr.le,
    sq_nonneg (δ*r)]

structure Cheap (u : Node S N) (δ : ℝ) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  first : u.Seen x
  second : u.Seen y
  left : 10000*u.cost x ≤ δ^2*u.radius i
  right : 10000*u.cost y ≤ δ^2*u.radius i

namespace Cheap

variable (g : Cheap u δ i x y)
include g

theorem pos : 0 < u.radius i := pos_of_mul_pos_right
  (lt_of_lt_of_le (mul_pos (by norm_num) (u.cost_pos _)) g.left) (sq_nonneg _)

theorem symm : Cheap u δ i y x := ⟨g.hit.symm,g.second,g.first,g.right,g.left⟩

theorem small (p : 0 < δ) (tiny : δ ≤ 1) : u.cost x ≤ u.radius i/2 := by
  linarith only [g.left,mul_le_mul_of_nonneg_right (pow_le_one₀ p.le tiny (n:=2)) g.pos.le,g.pos]

theorem window (p : 0 < δ) (tiny : δ ≤ 1) :
    u.radius i/2 ≤ ‖S.W N i‖ ∧ ‖S.W N i‖ ≤ 2*u.radius i :=
  u.window _ ((u.center x).trans (g.small p tiny))

theorem next (a : Prepared S N α θ o) (p : 0 < δ) (tiny : δ ≤ 1)
    (large : δ*‖S.W N i‖ < ‖S.Q i x‖) : δ*u.radius i/4 ≤ ‖S.Q i y‖ := by
  have w := g.window p tiny
  have d := half_le_self g.pos.le
  have s := g.small p tiny
  have t := g.symm.small p tiny
  refine limit p g.pos (d:=max (u.cost x) (u.cost y)) ?_ (norm_nonneg _)
    (difference g.hit.symm ((a.control g.second).grow (le_max_right _ _))
      ((a.control g.first).grow (le_max_left _ _)) ((max_le s t).trans d)
      w.2 (a.alt_cap g.hit.mem)) ?_
  · rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10000)]
    exact max_le g.left g.right
  · linarith only [large,mul_le_mul_of_nonneg_left w.1 p.le]

theorem motion (a : Prepared S N α θ o) (p : 0 < δ) (tiny : δ ≤ 1)
    (large : δ*‖S.W N i‖ < ‖S.Q i x‖) :
    LiftedSlice.Band S i x y (δ*u.radius i/4) (6*u.radius i) := by
  have upper := a.cost_foot g.first g.hit.mem ((g.small p tiny).trans
    (half_le_self g.pos.le)) le_rfl
  have other := a.cost_foot g.second g.hit.mem ((g.symm.small p tiny).trans
    (half_le_self g.pos.le)) le_rfl
  rintro z (rfl|rfl)
  · refine ⟨?_,upper.1⟩
    linarith only [large,mul_le_mul_of_nonneg_left (g.window p tiny).1 p.le,mul_pos p g.pos]
  · exact ⟨g.next a p tiny large,other.1⟩

theorem split (a : Prepared S N α θ o) (p : 0 < δ) (tiny : δ ≤ 1)
    (cost : 2*α ≤ δ) : Polar.Witness S N δ i x y ∨
    LiftedSlice.Band S i x y (δ*u.radius i/4) (6*u.radius i) := by
  rcases le_or_gt ‖S.Q i x‖ (δ*‖S.W N i‖) with l|l
  · rcases le_or_gt ‖S.Q i y‖ (δ*‖S.W N i‖) with r|r
    · have h := g.hit.mem
      have z := a.alt_pos h
      have b : 0 < ‖S.W N i‖ := (half_pos g.pos).trans_le (g.window p tiny).1
      refine .inl ⟨g.hit,z,div_pos b z,?_,fun _ e => e.elim (fun t => t.symm ▸ l)
        fun t => t.symm ▸ r⟩
      rw [Sample.beta,div_le_iff₀ z]
      linarith only [a.hor _ h,mul_le_of_le_one_right a.pos.le ((a.diam i h).trans a.cap),
        cost,mul_le_mul_of_nonneg_left (a.height _ h).1 p.le]
    · exact .inr fun z e => g.symm.motion a p tiny r z e.symm
  · exact .inr (g.motion a p tiny l)

end Cheap
end Voronoi.Exponent.NearFoot
