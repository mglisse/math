import Voronoi.Transverse.Power

/-!
# Comparing viewing directions with one short offset
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

/-- The gap in one of the directions chosen at the nearer center is
controlled by a single offset at the other center. -/
theorem Pose.offset_power (h : Pose S i) (k : Pose S j)
    (hx : x ∈ i) (hy : ‖(S.L y).p‖ ≤ 201*S.d j) (ord : ‖S.X j‖ ≤ ‖S.X i‖) :
    2*inner ℝ ((S.L y).p-(S.L x).p) (view S i) + ‖S.X i‖ * (aim S i y)^2 ≤
      50000 * (mass S i+mass S j) := by
  have t : (S.L y).score (S.X i) ≤ (S.L x).score (S.X i) := (S.s.mark i h.mem).wins.win hx y
  unfold Site.score at t
  have a := ((S.L x).sizes (S.X i)).2.trans (h.size x hx)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  have e : S.d j^2 ≤ ‖S.X i‖ * mass S j :=
    k.moment.symm.le.trans (mul_le_mul_of_nonneg_right ord k.ma.le)
  apply le_of_mul_le_mul_left _ h.length
  rw [mul_add,mul_left_comm,h.dot,inner_sub_left,← mul_assoc ‖S.X i‖ ‖S.X i‖,← sq,
    ← mul_pow,h.station,sq_abs,mul_left_comm, mul_add ‖S.X i‖,h.moment]
  linarith only [t,b,e,pow_le_pow_left₀ (norm_nonneg _) hy 2,sq_nonneg ‖(S.L x).p‖,
    sq_nonneg (S.d i),sq_nonneg (S.d j)]

theorem drift (u v W Z : R3) (h : ‖u‖ ≤ M) (g : ‖v‖ ≤ M) :
    2*inner ℝ (u-v) W - 2*inner ℝ (u-v) Z ≤ 4*M*‖W-Z‖ := by
  have t := (real_inner_le_norm (u-v) (W-Z)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h g)) (norm_nonneg _))
  rw [inner_sub_right] at t
  linarith only [t]

/-- At the more distant center we only need one supporting label
whose offset is bounded on the smaller center's diameter scale. -/
theorem Pose.cross_power (h : Pose S i) (k : Pose S j) (hx : x ∈ i)
    (hy : y ∈ j) (base : ‖(S.L y).p‖ ≤ 201*S.d i) (ord : ‖S.X i‖ ≤ ‖S.X j‖) :
    ‖S.X j‖ * (aim S j x)^2 ≤
      150000*(mass S i+mass S j)+804*S.d i*‖view S i-view S j‖ := by
  have off := ((S.L x).sizes (S.X i)).1.trans (h.size x hx)
  have a := h.offset_power h hx base le_rfl
  have b := k.offset_power h hy off ord
  rw [← neg_sub,inner_neg_left] at a
  linarith only [a,b,drift _ _ (view S i) (view S j) off base,
    mul_nonneg h.length.le (sq_nonneg (aim S i y)),k.ma]

theorem Pose.cross_angle (h : Pose S i) (k : Pose S j) (hx : x ∈ i)
    (hy : y ∈ j) (base : ‖(S.L y).p‖ ≤ 201*S.d i) (ord : ‖S.X i‖ ≤ ‖S.X j‖) :
    (aim S j x)^2 ≤
      150000*(aperture S i+aperture S j)^2 +
      804*(aperture S i+aperture S j)*‖view S i-view S j‖ := by
  have w : mass S i+mass S j ≤ ‖S.X j‖*(aperture S i+aperture S j)^2 := by
    have e : aperture S i^2+aperture S j^2 ≤ (aperture S i+aperture S j)^2 := by
      linarith only [mul_pos h.ap k.ap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e k.length.le)
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ord (sq_nonneg _))
      rw [sq,← mul_assoc,h.spread,mass]
    · rw [sq,← mul_assoc,k.spread,mass]
  have p : S.d i ≤ ‖S.X j‖*(aperture S i+aperture S j) := by
    linarith only [h.spread,mul_le_mul_of_nonneg_right ord h.ap.le,mul_pos k.length k.ap]
  apply le_of_mul_le_mul_left _ k.length
  linarith only [h.cross_power k hx hy base ord,w,
    mul_le_mul_of_nonneg_right p (norm_nonneg (view S i-view S j))]

def coef (K : ℝ) := 150001 + 804*404*K
def cone (K : ℝ) := K*(2*coef K+402)

theorem cone_pos (p : 0 < K) : 0 < cone K := by
  unfold cone coef
  positivity

theorem solve (pk : 0 < K) (pa : 0 < M) (h : R^2 ≤
    150000*M^2 + 804*M*(K*(2*R+402*M))) : R ≤ coef K*M := by
  rcases le_total R M with t|t
  · exact t.trans (le_mul_of_one_le_left pa.le (by unfold coef; linarith only [pk]))
  apply le_of_mul_le_mul_left _ (pa.trans_le t)
  unfold coef
  have v := mul_le_mul_of_nonneg_right t pa.le
  linarith only [h,v,mul_le_mul_of_nonneg_left v pk.le,mul_pos (pa.trans_le t) pa]

/-- One pair of separated directions suffices at this mark. The two
labels are free to differ from both of the labels in the graph test. -/
def Broad (S : Sample R3 χ) (i : Finset S.label) (K : ℝ) :=
  ∃ A, 0 < A ∧ K = cone A ∧ ∃ x ∈ i, ∃ y ∈ i, Across A (S.L x).u (S.L y).u

theorem Broad.angle {w : S.label} (b : Broad S i K) (h : Pose S i) (k : Pose S j)
    (hw : w ∈ j) (base : ‖(S.L w).p‖ ≤ 201*S.d i) (ord : ‖S.X i‖ ≤ ‖S.X j‖)
    (cap : ‖view S i-view S j‖ ≤ 1) :
    ‖view S i-view S j‖ ≤ K*(aperture S i+aperture S j) := by
  obtain ⟨A,p,rfl,x,hx,y,hy,f⟩ := b
  let R := max (aim S j x) (aim S j y)
  let a := aperture S i+aperture S j
  have pa : 0 < a := add_pos h.ap k.ap
  have ub : ‖view S i-view S j‖ ≤ A*(2*R+402*a) := by
    refine (f _ _ h.unit k.unit cap).trans (mul_le_mul_of_nonneg_left ?_ p.le)
    change aim S i x+aim S i y+aim S j x+aim S j y ≤ _
    unfold R a
    linarith only [h.projection hx,h.projection hy,k.ap,
      le_max_left (aim S j x) (aim S j y),le_max_right (aim S j x) (aim S j y)]
  have t : R^2 ≤ 150000*a^2 + 804*a*‖view S i-view S j‖ := by
    rcases max_choice (aim S j x) (aim S j y) with l|l
    · exact (congrArg (fun t => t^2) l).le.trans (h.cross_angle k hx hw base ord)
    · exact (congrArg (fun t => t^2) l).le.trans (h.cross_angle k hy hw base ord)
  have g : R ≤ coef A*a := solve p pa
    (t.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ub (by positivity))))
  change _ ≤ cone A*a
  unfold cone
  linarith only [ub,mul_le_mul_of_nonneg_left g p.le]

theorem Broad.compare {w z : S.label} (b : Broad S i K) (c : Broad S j K)
    (h : Pose S i) (k : Pose S j) (hw : w ∈ i) (hz : z ∈ j)
    (small : ‖(S.L w).p‖ ≤ 201*S.d j) (other : ‖(S.L z).p‖ ≤ 201*S.d i)
    (cap : ‖view S i-view S j‖ ≤ 1) :
    ‖view S i-view S j‖ ≤ K*(aperture S i+aperture S j) := by
  rcases le_total ‖S.X i‖ ‖S.X j‖ with a|a
  · exact b.angle h k hz other a cap
  rw [norm_sub_rev,add_comm]
  exact c.angle k h hw small a (by rwa [norm_sub_rev])

end
end Voronoi.Transverse
