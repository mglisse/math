import Voronoi.Exponent.LiftedSlice

/-!
# An omitted point on the projection sphere

A lifted site point at level L cannot coincide under projection
with a chord point at that level unless it is an endpoint. Its
own tangent to the squared norm provides the reverse support.
-/

namespace Voronoi.Exponent.LiftedSlice

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {L u : ℝ} {O P Q : E}

theorem tangent (P Q : E) : 2*inner ℝ P Q ≤ ‖P‖^2+‖Q‖^2 := by
  have n := sq_nonneg ‖P-Q‖
  rw [norm_sub_sq_real] at n
  linarith only [n]

theorem Chord.at_site (c : Chord S) (P : E) (hu : u ∈ Icc (0:ℝ) 1) :
    2*inner ℝ P (c.point u) ≤ ‖P‖^2+c.height u := by
  rw [point,inner_add_right,real_inner_smul_right,real_inner_smul_right,height]
  linarith only [mul_le_mul_of_nonneg_left (tangent P c.a) (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left (tangent P c.b) hu.1]

theorem radial_tangent (below : ‖O‖^2 < ‖P‖^2)
    (support : inner ℝ P Q ≤ ‖P‖^2) (ne : Q ≠ O) (eq : radial O Q = radial O P) :
    ‖Q-O‖ ≤ ‖P-O‖ := by
  have pn : P ≠ O := fun e => (lt_irrefl _ (e ▸ below))
  have px := norm_pos_iff.mpr (sub_ne_zero.mpr pn)
  have qx := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have dot := congrArg (fun z => inner ℝ P z) eq
  change inner ℝ P (‖Q-O‖⁻¹ • (Q-O)) = inner ℝ P (‖P-O‖⁻¹ • (P-O)) at dot
  rw [real_inner_smul_right,real_inner_smul_right,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,← div_eq_inv_mul,← div_eq_inv_mul,
    div_eq_div_iff qx.ne' px.ne'] at dot
  have pos : 0 < ‖P‖^2 - inner ℝ P O := by linarith only [below,tangent P O]
  apply le_of_mul_le_mul_left _ pos
  linarith only [dot,mul_le_mul_of_nonneg_right support px.le]

theorem site_projection (c : Chord S) (hO : O ∈ S) (hP : P ∈ S)
    (below : ‖O‖^2 < L) (level : ‖P‖^2 = L) (hu : u ∈ Icc (0:ℝ) 1)
    (height : c.height u = L) (eq : radial O (c.point u) = radial O P) :
    P = c.a ∨ P = c.b := by
  have pn : P ≠ O := by intro e; rw [e] at level; exact below.ne level
  have cn := c.point_ne hO below height
  have a := radial_le c ((c.bound _ hO).trans_lt below) ((c.exposed u).trans height)
    ((c.bound _ hP).trans level.le) pn eq
  have b := radial_tangent (below.trans_eq level.symm)
    (by linarith only [level,height,c.at_site P hu] :
      inner ℝ P (c.point u) ≤ ‖P‖^2) cn eq
  unfold radial at eq
  rw [le_antisymm b a] at eq
  have step := congrArg (fun z => ‖P-O‖ • z) eq
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr pn)
  have same : c.point u = P := by
    simpa only [smul_smul,mul_inv_cancel₀ nz,one_smul,sub_left_inj] using step
  apply c.exhaustive _ hP
  change c.value P = _
  rw [← same,c.exposed,same,height,level]

theorem SlicePath.pole {C : ℝ → Chord S} (p : SlicePath C L)
    (hO : O ∈ S) (hP : P ∈ S) (below : ‖O‖^2 < L) (level : ‖P‖^2 = L)
    (away : ∀ s ∈ Icc (0:ℝ) 1, P ≠ (C s).a ∧ P ≠ (C s).b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    p.draw O t ≠ radial O P := by
  intro eq
  obtain ⟨a,b⟩ := p.cert.range t ht
  exact (site_projection _ hO hP below level b (p.level ht) eq).elim
    (away _ a).1 (away _ a).2

end Voronoi.Exponent.LiftedSlice
