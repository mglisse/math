import Voronoi.Exponent.LocalSecants

/-!
# The approximate plane at equality of two maxima

The normal of the plane is the difference of the two reference feet.
Only actual gradients at the two points being compared are needed.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f g : Frame E} {Q R X Y Z U : E} {i : Site E}
variable {γ ε δ r : ℝ}

theorem increment (hX : ‖s.Q i X - Q‖ ≤ δ) (hY : ‖s.Q i Y - Q‖ ≤ δ) :
    |s.f i Y - s.f i X - inner ℝ Q (Y-X)| ≤ δ*‖Y-X‖ := by
  have a := (abs_real_inner_le_norm (s.Q i X-Q) (Y-X)).trans
    (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  have b := (abs_real_inner_le_norm (s.Q i Y-Q) (Y-X)).trans
    (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have c := secant_one s i X (Y-X)
  rw [add_sub_cancel,inner_add_left] at c
  rw [inner_sub_left,abs_le] at a b
  rw [abs_le]
  constructor <;> linarith only [c,a.1,a.2,b.1,b.2]

variable {ι α β : Type*} {V : Finset ι} {P : ι → E} {x y : ι}
variable {A : α → Site E} {B : β → Site E} {a : ι → α} {b : ι → β}

structure Side (s : Scale E) (V : Finset ι) (P : ι → E)
    (A : α → Site E) (a : ι → α) (Q : E) (δ : ℝ) : Prop where
  gradients : ∀ i, ∀ x ∈ V, ‖s.Q (A i) (P x) - Q‖ ≤ δ
  wins : Comparisons.UniqueWins V a (fun i z => s.f (A i) (P z))

theorem Side.weak (h : Side s V P A a Q δ) (hx : x ∈ V) (i : α) :
    s.f (A i) (P x) ≤ s.f (A (a x)) (P x) := by
  by_cases e : a x = i
  · rw [e]
  · exact (h.wins x hx i e).le

theorem Side.increment (h : Side s V P A a Q δ) (hx : x ∈ V) (hy : y ∈ V) :
    |s.f (A (a y)) (P y) - s.f (A (a x)) (P x) - inner ℝ Q (P y-P x)| ≤ δ*‖P y-P x‖ :=
  Comparisons.max_increment (fun i => s.f (A i) (P x)) (fun i => s.f (A i) (P y))
    (a x) (a y) (h.weak hx _) (h.weak hy _)
    (Local.increment (h.gradients _ _ hx) (h.gradients _ _ hy))
    (Local.increment (h.gradients _ _ hx) (h.gradients _ _ hy))

theorem plane (left : Side s V P A a Q δ) (right : Side s V P B b R δ)
    (ties : ∀ z ∈ V, s.f (A (a z)) (P z) = s.f (B (b z)) (P z))
    (hx : x ∈ V) (hy : y ∈ V) :
    |inner ℝ (P y-P x) (Q-R)| ≤ 2*δ*‖P y-P x‖ := by
  have h := right.increment hx hy
  rw [← ties _ hx,← ties _ hy] at h
  have z := Comparisons.common_secant (left.increment hx hy) h
  rwa [real_inner_comm,inner_sub_left,mul_assoc]

theorem near_plane (left : Side s V P A a Q δ) (right : Side s V P B b R δ)
    (ties : ∀ z ∈ V, s.f (A (a z)) (P z) = s.f (B (b z)) (P z))
    (pr : 0 < r) (normal : Q-R = r • g.N) (small : 2*δ ≤ r*ε)
    (hx : x ∈ V) (hy : y ∈ V) :
    |inner ℝ (P y-P x) g.N| ≤ ε*‖P y-P x‖ := by
  have h := (plane left right ties hx hy).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [normal,real_inner_smul_right,abs_mul,abs_of_pos pr,mul_assoc] at h
  exact le_of_mul_le_mul_left h pr

/-- The selected error vector f.e is transverse to the small-secant
normal. This estimate has a harmless factor two. -/
theorem transverse_margin (orth : inner ℝ f.e g.T = 0) :
    |inner ℝ g.N f.N| ≤ 2*|inner ℝ f.e g.e| := by
  have comp : inner ℝ f.e g.N * inner ℝ g.N f.N +
        inner ℝ f.e g.e * inner ℝ g.e f.N = 0 := by
    have e := congrArg (fun z => inner ℝ z f.N) (g.split f.e)
    simp only [inner_add_left,real_inner_smul_left,orth,zero_mul,add_zero,f.eN] at e
    exact e.symm
  have b := axis_bound f.normN g.e
  rw [g.norme] at b
  have z := mul_le_mul_of_nonneg_left b (abs_nonneg (inner ℝ f.e g.e))
  rw [← abs_mul,mul_one,eq_neg_of_add_eq_zero_right comp] at z
  have size := g.norm_bound f.e
  rw [orth,abs_zero,add_zero,f.norme] at size
  have a := axis_bound f.normN g.N
  rw [g.normN] at a
  rw [abs_neg,abs_mul] at z
  linarith only [z,mul_le_mul_of_nonneg_right size (abs_nonneg (inner ℝ g.N f.N)),
    mul_le_mul_of_nonneg_left a (abs_nonneg (inner ℝ f.e g.e))]

theorem oriented_secant (normal : |inner ℝ Z g.N| ≤ ε*‖Z‖)
    (tangent : inner ℝ Z g.T = 0) (order : 0 ≤ inner ℝ Z g.e)
    (margin : 3*ε ≤ inner ℝ f.e g.e) :
    ε*‖Z‖ ≤ inner ℝ f.e Z := by
  have h : inner ℝ f.e Z = inner ℝ Z g.N * inner ℝ f.e g.N +
      inner ℝ Z g.e * inner ℝ f.e g.e := by
    have e := congrArg (fun v => inner ℝ f.e v) (g.split Z)
    simpa only [inner_add_right,real_inner_smul_right,tangent,zero_mul,add_zero] using e
  have a := axis_bound g.normN f.e
  have b := axis_bound g.norme f.e
  rw [f.norme] at a b
  have low := g.norm_bound Z
  rw [tangent,abs_zero,add_zero,abs_of_nonneg order] at low
  have err := mul_le_mul_of_nonneg_left a (abs_nonneg (inner ℝ Z g.N))
  rw [← abs_mul,mul_one] at err
  have diff := (axis_bound g.norme Z)
  rw [abs_of_nonneg order] at diff
  have rem := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) (sub_nonneg.mpr diff)
  linarith only [h,rem,normal,low,(abs_le.mp err).1,
    mul_le_mul_of_nonneg_left margin (norm_nonneg Z)]

end Voronoi.Exponent.Local
