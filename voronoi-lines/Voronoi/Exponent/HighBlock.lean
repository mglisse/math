import Voronoi.Exponent.Similarity

/-!
# Large witnesses on a diameter band

Use the vertical coordinate of one perpendicular offset as origin.
Winning at height at least H pins all the other vertical offsets up
to 3K²/H, including labels that do not occur at the same center.
-/

namespace Voronoi.Exponent.Tall

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X Y : E} {i j : Site E} {H K P ξ : ℝ} {u : Units E}

structure High (N : E) (i : Site E) (Y : E) (H K : ℝ) : Prop where
  alt : H ≤ z N Y
  hor : ‖h N Y‖ ≤ K
  bound : ‖i.foot Y‖ ≤ K
  tilt : |z N i.u| ≤ K/H

theorem High.bounds (h : High N i Y H K) : ‖i.p‖ ≤ K ∧ |i.station Y| ≤ K := by
  have eq := i.station_norm (i.station Y)
  rw [← Site.foot] at eq
  have sq := pow_le_pow_left₀ (norm_nonneg _) h.bound 2
  have pk := (norm_nonneg _).trans h.bound
  constructor
  · nlinarith only [eq,sq,pk,sq_nonneg (i.station Y),norm_nonneg i.p]
  · nlinarith only [eq,sq,pk,sq_nonneg ‖i.p‖,sq_abs (i.station Y),abs_nonneg (i.station Y)]

theorem High.offset (w : High N i Y H K) (unit : ‖N‖ = 1) (ph : 0 < H)
    (other : ‖j.p‖ ≤ K) (win : j.score Y ≤ i.score Y) :
    z N j.p - z N i.p ≤ 3*K^2/H := by
  rw [le_div_iff₀ ph]
  rcases le_total (z N j.p) (z N i.p) with small|large
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr small) ph.le).trans (by positivity)
  have pk := (norm_nonneg _).trans w.hor
  have hor (p : E) (b : ‖p‖ ≤ K) : |inner ℝ (h N p) (h N Y)| ≤ K^2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((h_bound unit p).trans b)
      w.hor (norm_nonneg _) pk).trans_eq (sq K).symm)
  rw [Site.score,Site.score,dot unit j.p,dot unit i.p] at win
  have a := pow_le_pow_left₀ (abs_nonneg _) w.bounds.2 2
  rw [sq_abs] at a
  linarith only [win,(abs_le.mp (hor i.p w.bounds.1)).2,(abs_le.mp (hor j.p other)).1,
    a,sq_nonneg (j.station Y),sq_nonneg ‖i.p‖,pow_le_pow_left₀ (norm_nonneg _) other 2,
    mul_le_mul_of_nonneg_left w.alt (sub_nonneg.mpr large)]

structure Data (N : E) (i : Site E) (P H K : ℝ) : Prop where
  bound : ‖i.p‖ ≤ K
  level : |z N i.p-P| ≤ 3*K^2/H
  tilt : |z N i.u| ≤ K/H

theorem High.data (w : High N i X H K) (q : High N j Y H K)
    (unit : ‖N‖ = 1) (ph : 0 < H)
    (win : j.score X ≤ i.score X) (win' : i.score Y ≤ j.score Y) :
    Data N i (z N j.p) H K := by
  refine ⟨w.bounds.1,abs_le.mpr ⟨?_,q.offset unit ph w.bounds.1 win'⟩,w.tilt⟩
  linarith only [w.offset unit ph q.bounds.1 win]

theorem Data.low (d : Data N i P H K) (unit : ‖N‖ = 1) (ph : 0 < H)
    (hor : ‖h N X‖ ≤ K) (lo : 0 ≤ z N X) (hi : z N X ≤ H) :
    |z N (i.foot X)-P| ≤ 5*K^2/H ∧ |z N (i.foot X)| ≤ 3*K := by
  have pk := (norm_nonneg _).trans hor
  have sta : |i.station X| ≤ 2*K := by
    rw [Site.station,dot unit]
    refine (abs_add_le _ _).trans ?_
    have a := (abs_real_inner_le_norm (h N i.u) (h N X)).trans
      (mul_le_mul ((h_bound unit _).trans_eq i.unit) hor (norm_nonneg _) zero_le_one)
    rw [abs_mul,abs_of_nonneg lo]
    have b := mul_le_mul d.tilt hi lo (by positivity)
    rw [div_mul_cancel₀ _ ph.ne'] at b
    linarith only [a,b]
  constructor
  · rw [Site.foot,Site.atStation,map_add,map_smul,smul_eq_mul,add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add d.level (mul_le_mul sta d.tilt (abs_nonneg _) (by positivity))).trans ?_
    field_simp
    linarith
  · refine (z_bound unit _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul,Real.norm_eq_abs,i.unit,mul_one]
    linarith only [sta,d.bound]

end Voronoi.Exponent.Tall
