import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Orders of witnesses

These lemmas give the finite order test of §3.2 and a quantitative
secant test at a common maximum. The scores may be nondifferentiable
maxima, provided that their individual increments satisfy the bounds.
-/

namespace Voronoi.Exponent.Comparisons

section Finite

variable {ι α β : Type*}

/-- Each label is consecutive in time, allowing weak inequalities. -/
def Consecutive (V : Finset ι) (t : ι → ℝ) (a : ι → α) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, t x ≤ t y → t y ≤ t z → a x = a z → a x = a y

/-- Each pair of label scores has one fixed direction of monotonicity
on this set of witnesses. Different pairs may have different directions. -/
def Ordered (V : Finset ι) (t : ι → ℝ) (F : α → ι → ℝ) : Prop :=
  ∀ i j, i ≠ j →
  (∀ x ∈ V, ∀ y ∈ V, t x ≤ t y → F i x - F j x ≤ F i y - F j y) ∨
  (∀ x ∈ V, ∀ y ∈ V, t x ≤ t y → F i y - F j y ≤ F i x - F j x)

def UniqueWins (V : Finset ι) (a : ι → α) (F : α → ι → ℝ) : Prop :=
  ∀ x ∈ V, ∀ j, a x ≠ j → F j x < F (a x) x

theorem consecutive_of_ordered {V : Finset ι} {t : ι → ℝ} {a : ι → α} {F : α → ι → ℝ}
    (wins : UniqueWins V a F) (ord : Ordered V t F) : Consecutive V t a := by
  intro x hx y hy z hz hxy hyz eq
  by_contra neq
  have mid := wins y hy _ (Ne.symm neq)
  rcases ord (a x) (a y) neq with h | h
  · linarith only [wins x hx _ neq, mid, h x hx y hy hxy]
  · have last := wins z hz (a y) (by rwa [← eq])
    rw [← eq] at last
    linarith only [mid,last,h y hy z hz hyz]

/-- Every nonempty such graph has a degree-one endpoint. In fact one
can take the latest edge and look for a predecessor on each side.
This form applies to any alleged cycle without counting its length. -/
theorem leaf {V : Finset ι} (hv : V.Nonempty) {t : ι → ℝ} {a : ι → α} {b : ι → β}
    (simple : ∀ x ∈ V, ∀ y ∈ V, a x = a y → b x = b y → x = y)
    (ca : Consecutive V t a) (cb : Consecutive V t b) :
    ∃ z ∈ V, (∀ x ∈ V, a x = a z → x = z) ∨ (∀ x ∈ V, b x = b z → x = z) := by
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image V t hv
  refine ⟨z,hz,?_⟩
  by_contra! h
  obtain ⟨⟨x,hx,ax,nx⟩,⟨y,hy,by',ny⟩⟩ := h
  rcases le_total (t x) (t y) with hxy | hyx
  · have eq := ca x hx y hy z hz hxy (hmax _ hy) ax
    exact ny (simple _ hy _ hz (eq.symm.trans ax) by')
  · have eq := cb y hy x hx z hz hyx (hmax _ hx) by'
    exact nx (simple _ hx _ hz ax (eq.symm.trans by'))

/-- Strict wins and the scalar gap tests exclude every simple nonempty
graph with each label incident to at least two edges. -/
theorem no_cycle {V : Finset ι} (hv : V.Nonempty) {t : ι → ℝ} {a : ι → α} {b : ι → β}
    {F : α → ι → ℝ} {G : β → ι → ℝ}
    (simple : ∀ x ∈ V, ∀ y ∈ V, a x = a y → b x = b y → x = y)
    (left : UniqueWins V a F) (right : UniqueWins V b G)
    (ofl : Ordered V t F) (ofr : Ordered V t G)
    (fa : ∀ z ∈ V, ∃ x ∈ V, a x = a z ∧ x ≠ z)
    (fb : ∀ z ∈ V, ∃ y ∈ V, b y = b z ∧ y ≠ z) : False := by
  obtain ⟨z,hz,h⟩ := leaf hv simple (consecutive_of_ordered left ofl)
    (consecutive_of_ordered right ofr)
  rcases h with ha | hb
  · obtain ⟨x,hx,eq,ne⟩ := fa z hz
    exact ne (ha x hx eq)
  · obtain ⟨y,hy,eq,ne⟩ := fb z hz
    exact ne (hb y hy eq)

end Finite

section Secants

variable {ι : Type*}

/-- The increment of a maximum has the same error bound as the
individual increments. Only the two actual optimizers are needed. -/
theorem max_increment (F G : ι → ℝ) (a b : ι) {L err : ℝ}
    (first : F b ≤ F a) (last : G a ≤ G b)
    (ga : |G a - F a - L| ≤ err) (gb : |G b - F b - L| ≤ err) :
    |G b - F a - L| ≤ err := by
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp ga).1], by linarith [(abs_le.mp gb).2]⟩

/-- If two maxima coincide at both witnesses, their common linear
parts give the approximate equation of the secant. -/
theorem common_secant {P Q L M err : ℝ}
    (a : |Q-P-L| ≤ err) (b : |Q-P-M| ≤ err) :
    |L-M| ≤ 2*err := by
  have := (abs_sub (Q-P-M) (Q-P-L)).trans (add_le_add b a)
  rwa [show Q-P-M-(Q-P-L) = L-M by ring, ← two_mul] at this

/-- Quantitative form of the transverse direction test. The secant
is close to the line of slope k. The gap increment differs little
from the row (a,b) on that displacement. If a + k*b has a positive
margin, the order in x fixes the order of the gap. -/
theorem secant_strict {x y k a b Δ e : ℝ}
    (hx : 0 < x)
    (slope : |y-k*x| ≤ e*x)
    (gap : |Δ-(a*x+b*y)| ≤ e*x)
    (margin : e + |b| * e < a+b*k) : 0 < Δ := by
  have h := mul_le_mul_of_nonneg_left slope (abs_nonneg b)
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).1,(abs_le.mp gap).1,mul_lt_mul_of_pos_right margin hx]

/-- A bound on the normal component in terms of the full length can
first be converted to an error relative to the horizontal component. -/
theorem secant_slope {x y k e : ℝ} (he : 0 ≤ e) (small : e ≤ 1/2)
    (normal : |y-k*x| ≤ e*(|x|+|y|)) :
    |y-k*x| ≤ (2*e*(1+|k|))*|x| := by
  have h : |y| ≤ |y-k*x|+|k| * |x| := by
    rw [← abs_mul]
    simpa using abs_add_le (y-k*x) (k*x)
  have heh := mul_le_mul_of_nonneg_left h he
  have hh := mul_le_mul_of_nonneg_right small (abs_nonneg (y-k*x))
  linarith only [normal,heh,hh]

theorem secant_unique {x y k e : ℝ} (he : 0 ≤ e) (small : e ≤ 1/2)
    (normal : |y-k*x| ≤ e*(|x|+|y|)) (hx : x = 0) : y = 0 := by
  have h := secant_slope he small normal
  rw [hx,mul_zero,sub_zero,abs_zero,mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end Secants

end Voronoi.Exponent.Comparisons
