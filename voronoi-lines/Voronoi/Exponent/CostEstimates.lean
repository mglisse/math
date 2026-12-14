import Voronoi.Exponent.LabelCost

/-!
# Label sizes at inner and outer witnesses
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {u : Node S N}
variable {o : Finset S.label}

namespace Prepared

variable (a : Prepared S N α θ o)
include a

theorem alt_cap (hi : i ∈ S.M) : |S.Z N i| ≤ 3 := by
  rw [abs_of_pos (a.alt_pos hi)]
  exact (a.height _ hi).2

theorem hor_cap (hi : i ∈ S.M) : ‖S.W N i‖ ≤ S.d i :=
  (a.hor _ hi).trans ((a.short hi).trans (by linarith only [S.positive_d i hi]))

theorem size_cap (hi : i ∈ S.M) (hx : x ∈ i) : size N (S.L x) ≤ 8*S.d i := by
  have p := S.positive_d _ hi
  have g : |z N (S.L x).u| ≤ (‖S.Q i x‖+‖S.W N i‖)/S.Z N i :=
    Site.tilt a.unit (a.alt_pos hi) _
  have t : ‖(S.L x).p‖ ≤ 2*S.d i := ((S.L x).sizes _).1.trans (a.foot hi hx)
  have w : |z N (S.L x).u| ≤ 6*S.d i := by
    refine g.trans ((div_le_iff₀ (a.alt_pos hi)).mpr ?_)
    linarith only [a.foot hi hx,a.hor_cap hi,
      mul_le_mul_of_nonneg_right (a.height i hi).1 p.le]
  unfold size
  linarith only [t,w]

theorem cost_upper (hi : i ∈ S.M) (hx : x ∈ i) (inside : u.core ≤ u.radius i) :
    u.cost x ≤ 8*S.d i + u.radius i := by
  have p := S.positive_d _ hi
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [a.size_cap hi hx,u.pos,inside]
  · linarith only [u.base i,a.hor_cap hi,p]
  · linarith only [inside,p]

theorem lower_alt (hi : i ∈ S.M) (hx : x ∈ i) (w : ‖S.W N i‖ ≤ 2*d)
    (foot : ‖S.Q i x‖ ≤ 6*d) : -(24*d^2) ≤ z N (S.Q i x) := by
  have g : |inner ℝ (S.W N i) (h N (S.Q i x))| ≤ 2*d*(6*d) :=
    (horizontal_dot a.unit _ _).trans (mul_le_mul w foot (norm_nonneg _) ((norm_nonneg _).trans w))
  apply (mul_le_mul_iff_right₀ (a.alt_pos hi)).mp
  linarith only [a.nonneg hi hx,a.power i x,(abs_le.mp g).2,sq_nonneg ‖S.Q i x‖,
    mul_le_mul_of_nonneg_right (a.height _ hi).1 (sq_nonneg d)]

theorem control (w : u.Seen x) : Controlled N (S.L x) (u.cost x) := by
  obtain ⟨i,hi,hx,b⟩ := w
  have p := u.cost_pos x
  have t : ‖S.W N i‖ ≤ 2*u.cost x := by
    linarith only [u.horizontal i,u.center x,b,u.small x]
  obtain ⟨q,f⟩ := foot_cap a.unit (u.ord x) t (a.alt_cap hi)
  have alt := a.lower_alt hi hx t q
  have e : z N (S.Q i x) = z N (S.L x).p +
      (S.L x).station (S.X i)*z N (S.L x).u := by
    rw [Sample.Q,Site.foot,Site.atStation,map_add,map_smul,smul_eq_mul]
  have l : |z N (S.L x).u| ≤ u.cost x :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (u.ord x)
  have b : ‖(S.L x).p‖ ≤ u.cost x :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (u.ord x)
  refine ⟨u.ord x,abs_le.mpr ⟨?_,?_⟩⟩
  · have d := mul_le_mul f l (abs_nonneg _) ((abs_nonneg _).trans f)
    rw [← abs_mul] at d
    linarith only [alt,e,(abs_le.mp d).2,sq_nonneg (u.cost x)]
  · linarith only [a.offset x,pow_le_pow_left₀ (norm_nonneg _) b 2,sq_nonneg (u.cost x)]

theorem cost_foot (w : u.Seen x) (hi : i ∈ S.M) (le : u.cost x ≤ d) (r : u.radius i ≤ d) :
    ‖S.Q i x‖ ≤ 6*d ∧ |z N (S.Q i x)| ≤ 35*d^2 := by
  apply ((a.control w).grow le).at_point a.unit _ (a.alt_cap hi)
  change ‖S.W N i‖ ≤ _
  linarith only [u.horizontal i,r,u.center x,le]

theorem spread (hi : i ∈ S.M) (hj : j ∈ S.M)
    (pi : d ≤ S.d i) (pj : d ≤ S.d j)
    (zi : ∃ x ∈ i, ‖S.Q i x‖ ≤ d ∧ z N (S.Q i x) ≤ d^2/100)
    (zj : ∃ y ∈ j, ‖S.Q j y‖ ≤ d ∧ z N (S.Q j y) ≤ d^2/100) :
    |S.Z N j-S.Z N i| * d ≤ 150*‖S.W N j-S.W N i‖ := by
  obtain ⟨x,hx,t,a₁⟩ := zi
  obtain ⟨y,hy,r,b₁⟩ := zj
  have p := (norm_nonneg _).trans r
  rcases le_total (S.Z N i) (S.Z N j) with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact (mul_le_mul_of_nonneg_left pi (sub_nonneg.mpr l)).trans
      (a.height_control hi hj hy (r.trans pi) (b₁.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ p pi 2) (by norm_num))))
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l),norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left pj (sub_nonneg.mpr l)).trans
      (a.height_control hj hi hx (t.trans pj) (a₁.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ p pj 2) (by norm_num))))

end Prepared
end Voronoi.Exponent.NearFoot
