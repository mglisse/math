import Voronoi.Exponent.Affine

/-!
# From a signed narrow cone to side signs and upward comparisons

The cone is a statement about rescaled gradients. The derivative
signs and pattern statements refer to physical line scores.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T U : E} {i j : Site E}
variable {w θ r ε t a b l : ℝ}

/-- The gradient is near the positive transverse axis with the same
scale l throughout one section of the box. -/
def Section (s : Scale E) (f : Frame E) (O T : E) (i j : Site E) (w ε t : ℝ) : Prop :=
  ∃ l : ℝ, 0 < l ∧
    |s.f i (O + t • T) - s.f j (O + t • T)| ≤ l*w/4 ∧
    ∀ y ∈ Icc (-w) w, ∀ x ∈ Icc (-w) w,
      let Y := O + disp f T t y x
      ‖(s.Q i Y - s.Q j Y) - l • f.e‖ ≤ ε*l

def Positive (s : Scale E) (f : Frame E) (O T : E) (i j : Site E)
    (θ r w ε : ℝ) : Prop :=
  ∀ t ∈ Icc (θ-r) (θ+r), Section s f O T i j w ε t

theorem secant_one (s : Scale E) (i : Site E) (Y Z : E) :
    2*(s.f i (Y+Z) - s.f i Y) = inner ℝ (s.Q i (Y+Z) + s.Q i Y) Z := by
  rw [s.score_shift,s.gradient_shift,inner_add_left,inner_add_left,real_inner_smul_left]
  ring

theorem secant (s : Scale E) (i j : Site E) (Y Z : E) :
    2*((s.f i (Y+Z) - s.f j (Y+Z)) - (s.f i Y - s.f j Y)) =
      inner ℝ (s.Q i (Y+Z)-s.Q j (Y+Z)) Z + inner ℝ (s.Q i Y-s.Q j Y) Z := by
  have a := secant_one s i Y Z
  have b := secant_one s j Y Z
  rw [inner_add_left] at a b
  rw [inner_sub_left,inner_sub_left]
  linarith

theorem cone_secant {y x : ℝ} (hy : y ∈ Icc (-w) w) (hx : x ∈ Icc (-w) w)
    (h : ‖U - l • f.e‖ ≤ ε*l) (small : ε ≤ 1/8) (pl : 0 < l) :
    |inner ℝ U (y • f.N + x • f.e) - l*x| ≤ l*w/4 := by
  have a := norm_add_le (y • f.N) (x • f.e)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,f.normN,f.norme,mul_one,mul_one] at a
  have left := h.trans (mul_le_mul_of_nonneg_right small pl.le)
  have right : ‖y • f.N + x • f.e‖ ≤ 2*w := by
    linarith only [a,abs_le.mpr hy,abs_le.mpr hx]
  have e := (abs_real_inner_le_norm (U-l • f.e) (y • f.N + x • f.e)).trans
    (mul_le_mul left right (norm_nonneg _) ((norm_nonneg _).trans left))
  rw [inner_sub_left,real_inner_smul_left,inner_add_right f.e,real_inner_smul_right,
    real_inner_smul_right,f.eN,f.ee,mul_zero,zero_add,mul_one] at e
  linarith only [e]

theorem cone_order (h : ‖U - l • f.e‖ ≤ ε*l) (small : ε ≤ 1/8) (pl : 0 < l) :
    0 < inner ℝ U f.e := by
  have d := (axis_bound f.norme (U-l • f.e)).trans h
  rw [inner_sub_left,real_inner_smul_left,f.ee,mul_one] at d
  linarith only [(abs_le.mp d).1,mul_le_mul_of_nonneg_right small pl.le,pl]

theorem unscale (s : Scale E) (i j : Site E) (Y : E) :
    i.score (s.physical Y) < j.score (s.physical Y) ↔ s.f i Y < s.f j Y :=
  (div_lt_div_iff_of_pos_right (pow_pos s.pos 2)).symm

theorem Section.barrier (h : Section s f O T i j w ε t) (small : ε ≤ 1/8)
    (pw : 0 < w) (dir : Transverse f T a b) {y : ℝ} (hy : y ∈ Icc (-w) w) :
    (affine s O dir).F i t y (-w) < (affine s O dir).F j t y (-w) ∧
    (affine s O dir).F j t y w < (affine s O dir).F i t y w := by
  obtain ⟨l,pl,h₀,cone⟩ := h
  have hz : (0:ℝ) ∈ Icc (-w) w := ⟨neg_nonpos.mpr pw.le,pw.le⟩
  let Y := O + t • T
  have b₀ : ‖(s.Q i Y - s.Q j Y)-l • f.e‖ ≤ ε*l := by
    simpa [disp,Y] using cone 0 hz 0 hz
  have clos (x : ℝ) (hx : x ∈ Icc (-w) w) :
      |s.f i (O+disp f T t y x) - s.f j (O+disp f T t y x) - l*x| ≤ l*w/2 := by
    have eq : O + disp f T t y x = Y + (y • f.N + x • f.e) := by
      unfold disp Y; abel
    have c := cone y hy x hx
    dsimp only at c
    rw [eq] at c ⊢
    have a := abs_le.mp (cone_secant hy hx b₀ small pl)
    have b := abs_le.mp (cone_secant hy hx c small pl)
    have g : |s.f i Y - s.f j Y| ≤ l*w/4 := h₀
    rw [abs_le] at g ⊢
    constructor <;> linarith only [g.1,g.2,secant s i j Y (y • f.N + x • f.e),
      a.1,a.2,b.1,b.2]
  change i.score (s.physical _) < j.score (s.physical _) ∧
    j.score (s.physical _) < i.score (s.physical _)
  rw [unscale,unscale]
  constructor
  · linarith only [(abs_le.mp (clos (-w) ⟨le_rfl,by linarith⟩)).2,mul_pos pl pw]
  · linarith only [(abs_le.mp (clos w ⟨by linarith,le_rfl⟩)).1,mul_pos pl pw]

theorem Section.up (h : Section s f O T i j w ε t) (small : ε ≤ 1/8)
    (dir : Transverse f T a b) {y : ℝ} (hy : y ∈ Icc (-w) w) :
    Crossing.Up (fun x => (affine s O dir).F i t y x - (affine s O dir).F j t y x)
      (-w) w := by
  obtain ⟨l,pl,_,cone⟩ := h
  let Y (x : ℝ) := O + disp f T t y x
  have d (x : ℝ) : HasDerivAt Y f.e x := by
    simpa only [one_smul] using (((hasDerivAt_id' x).smul_const f.e).const_add
      (t • T + y • f.N)).const_add O
  let q := affine s O dir
  have deriv (x : ℝ) : HasDerivAt (fun z => q.F i t y z - q.F j t y z)
      (inner ℝ (s.Q i (Y x)-s.Q j (Y x)) f.e * s.D^2) x := by
    have u := (s.gap_deriv i j (d x)).mul_const (s.D^2)
    convert u using 1
    funext z
    unfold Scale.f
    rw [← sub_div,div_mul_cancel₀ _ (pow_ne_zero 2 s.pos.ne')]
    rfl
  refine ⟨(continuous_iff_continuousAt.mpr fun x => (deriv x).continuousAt).continuousOn,?_⟩
  intro x hx _
  exact ⟨_,mul_pos (cone_order (cone y hy x hx) small pl) (pow_pos s.pos 2),deriv x⟩

end Voronoi.Exponent.Local
