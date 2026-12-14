import Voronoi.Exponent.BoundedRows

/-!
# Large diameters compared with every tested label cost

The full-sample distant supporter makes the displacements almost
horizontal in an enlarged chart. All tested labels have almost
vertical residuals there, including away from their own wins.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

open Local
variable {s : Scale E} {J R B : ℝ} {v w : S.label} {T : E}

structure Wide (ε B R : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  big : 1 ≤ B
  far : 100 ≤ R
  residual : 8 ≤ ε*B
  flat : 600*B ≤ ε*R

theorem wide (pos : 0 < ε) (small : ε ≤ 1) : ∃ B R, Wide ε B R := by
  let B := max 1 (8/ε)
  let R := max 100 (600*B/ε)
  refine ⟨B,R,pos,small,le_max_left _ _,le_max_left _ _,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ pos).mp (le_max_right _ _)
  · rw [mul_comm ε]
    exact (div_le_iff₀ pos).mp (le_max_right _ _)

namespace Wide

variable (f : Wide ε B R)
include f

theorem pb : 0 < B := zero_lt_one.trans_le f.big

theorem small_foot (t : Prepared S N α θ o) (pd : 0 < d) (g : Row u η d i x y) :
    ∃ x ∈ i, ‖S.Q i x‖ ≤ R*d ∧ z N (S.Q i x) ≤ (R*d)^2/100 := by
  obtain ⟨x,hx,a,b⟩ := g.foot t
  have h := mul_le_mul_of_nonneg_right f.far pd.le
  exact ⟨x,hx,by linarith only [a,h,pd],by
    linarith only [(abs_le.mp b).2,pow_le_pow_left₀ (by positivity) h 2,sq_nonneg d]⟩

theorem height (t : Prepared S N α θ o) (pd : 0 < d)
    (g : Row u η d i x y) (a : R*d ≤ S.d i) (h : Row u η d j v w) (b : R*d ≤ S.d j) :
    |S.Z N j-S.Z N i| * (B*d) ≤ ε/4*‖S.W N j-S.W N i‖ := by
  have m := t.spread g.mem h.mem a b (f.small_foot t pd g) (f.small_foot t pd h)
  apply (mul_le_mul_iff_right₀ (by linarith only [f.far] : 0 < R)).mp
  linarith only [mul_le_mul_of_nonneg_left m f.pb.le,
    mul_le_mul_of_nonneg_right f.flat (norm_nonneg (S.W N j-S.W N i))]

theorem scale (t : Prepared S N α θ o) (g : Row u η d i x y) (pe : 0 < η)
    (small : 10*B*θ ≤ η) : B*d ≤ 1 := by
  apply (mul_le_mul_iff_right₀ pe).mp
  linarith only [small,mul_le_mul_of_nonneg_left (g.upper t) f.pb.le]

theorem aligned (t : Prepared S N α θ o) (g : Row u η d i x y)
    (ne : s.N = N) (eq : s.D = B*d) (pd : 0 < d) (tiny : d ≤ 1/24)
    {l : S.label} (seen : u.Seen l) (le : u.cost l ≤ d) :
    ‖s.v (S.L l)‖ ≤ 4 ∧ Aligned N (s.A (S.L l) (S.Y s i)) 4 ε := by
  have q := (t.cost_foot seen g.mem le g.radius).1
  have tz := (le_abs_self _).trans ((z_bound t.unit _).trans q)
  have size := mul_le_mul_of_nonneg_right f.big pd.le
  constructor
  · have tilt : |z s.N (S.L l).u| ≤ 1*s.D := by
      rw [ne,eq]
      linarith only [((t.control seen).grow le).tilt,size]
    exact (Scale.direction_size tilt).trans (by norm_num)
  · let X := S.X i-S.Q i l
    refine ⟨z N X,?_,?_⟩
    · have h : 1/2 ≤ z N (S.X i) := (t.height _ g.mem).1
      unfold X
      rw [map_sub]
      linarith only [h,tz,tiny]
    · change ‖S.res s i l-z N X • N‖ ≤ _
      rw [Sample.res_eq,Site.residual,chart_split,ne]
      change ‖s.D⁻¹ • h N X + z N X • N - z N X • N‖ ≤ _
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),
        ← div_eq_inv_mul,div_le_iff₀ s.pos,eq]
      unfold X
      rw [map_sub]
      have h : ‖Height.h N (S.X i)‖ ≤ 2*d := g.hor
      exact (norm_sub_le _ _).trans (by
        linarith only [h,(h_bound t.unit _).trans q,mul_le_mul_of_nonneg_right f.residual pd.le])

theorem inner (t : Prepared S N α θ o) (ne : s.N = N) (eq : s.D = B*d) (pd : 0 < d)
    (g : Row u η d i x y) (a : R*d ≤ S.d i) (p : u.radius i ≤ r)
    (h : Row u η d j v w) (b : R*d ≤ S.d j) (q : u.radius j ≤ r) :
    ‖S.Y s j-S.Y s i‖ ≤ 4*r/s.D := by
  have d := query_distance (S:=S) s i j
  rw [ne] at d
  refine d.2.trans ?_
  rw [le_div_iff₀ s.pos,add_mul,div_mul_cancel₀ _ s.pos.ne',eq]
  linarith only [f.height t pd g a h b,q,p,u.diff j i,
    mul_le_mul_of_nonneg_right f.small (norm_nonneg (S.W N j-S.W N i)),
    norm_nonneg (S.W N j-S.W N i)]

end Wide
end Voronoi.Exponent.NearFoot
