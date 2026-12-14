import FreeLines.Geometry
import Mathlib.Tactic.Positivity

/-!
# Value and Lipschitz bounds on the quarter cube

The quantity sup |f| + (3/4) Lip(f) is submultiplicative and the four
coordinate functions have bound 1. This gives the same arithmetic as the
coefficient majorants in Appendix B, without representing polynomials.
-/

noncomputable section
namespace FreeLines.Explicit

abbrev Scalar := Chart → ℝ
def cube : Set Chart := Metric.closedBall 0 (1/4)

theorem coords {x : Chart} (h : x ∈ cube) :
    |x.1| ≤ 1/4 ∧ |x.2.1| ≤ 1/4 ∧ |x.2.2.1| ≤ 1/4 ∧ |x.2.2.2| ≤ 1/4 := by
  simpa only [cube, Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs]
    using h

theorem dist_coords (x y : Chart) :
    |x.1-y.1| ≤ dist x y ∧ |x.2.1-y.2.1| ≤ dist x y ∧
    |x.2.2.1-y.2.2.1| ≤ dist x y ∧ |x.2.2.2-y.2.2.2| ≤ dist x y := by
  have h : ‖x - y‖ ≤ dist x y := (dist_eq_norm x y).symm.le
  simpa only [norm_prod_le_iff, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] using h

def Bound (k : ℝ) (f : Scalar) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + 3/4*b ≤ k ∧
    (∀ x ∈ cube, |f x| ≤ a) ∧
    ∀ x ∈ cube, ∀ y ∈ cube, |f x - f y| ≤ b * dist x y

namespace Bound
variable {f g : Scalar} {k l : ℝ}

theorem nonneg (h : Bound k f) : 0 ≤ k := by
  obtain ⟨_,_,a,b,h,_⟩ := h
  linarith

theorem mono (h : Bound k f) (hle : k ≤ l) : Bound l f := by
  obtain ⟨a,b,ha,hb,hc,rest⟩ := h
  exact ⟨a,b,ha,hb,hc.trans hle,rest⟩

theorem value (h : Bound k f) {x : Chart} (hx : x ∈ cube) : |f x| ≤ k := by
  obtain ⟨_,_,_,hb,hc,hv,_⟩ := h
  linarith only [hv _ hx,hb,hc]

theorem lip (h : Bound k f) {x y : Chart} (hx : x ∈ cube) (hy : y ∈ cube) :
    |f x - f y| ≤ 4/3*k * dist x y := by
  obtain ⟨_,_,ha,_,hc,_,hl⟩ := h
  exact (hl x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

theorem const {x : ℝ} (h : |x| ≤ k) : Bound k (fun _ => x) :=
  ⟨|x|,0,abs_nonneg _,le_rfl,by simpa using h,
   fun _ _ => le_rfl,fun _ _ _ _ => by simp⟩

theorem add (h : Bound k f) (i : Bound l g) : Bound (k+l) (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,hk,hf,hF⟩ := h
  obtain ⟨c,d,hc,hd,hl,hg,hG⟩ := i
  refine ⟨a+c,b+d,by positivity,by positivity,by linarith,?_,?_⟩
  · exact fun x hx => (abs_add_le ..).trans (add_le_add (hf x hx) (hg x hx))
  · intro x hx y hy
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add (hF x hx y hy) (hG x hx y hy))

theorem neg (h : Bound k f) : Bound k (fun x => -f x) := by
  obtain ⟨a,b,ha,hb,hk,hf,hF⟩ := h
  refine ⟨a,b,ha,hb,hk,fun x hx => by simpa using hf x hx,?_⟩
  intro x hx y hy
  rw [neg_sub_neg, abs_sub_comm]
  exact hF x hx y hy

theorem sub (h : Bound k f) (i : Bound l g) : Bound (k+l) (fun x => f x - g x) :=
  by simpa only [sub_eq_add_neg] using h.add i.neg

theorem mul (h : Bound k f) (i : Bound l g) : Bound (k*l) (fun x => f x * g x) := by
  have hk' := h.nonneg
  obtain ⟨a,b,ha,hb,hk,hf,hF⟩ := h
  obtain ⟨c,d,hc,hd,hl,hg,hG⟩ := i
  refine ⟨a*c,a*d+b*c,by positivity,by positivity,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul hk hl (by positivity) hk')
    nlinarith only [mul_nonneg hb hd]
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (hf _ hx) (hg _ hx) (abs_nonneg _) ha
  · intro x hx y hy
    rw [show f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, show (a*d+b*c)*dist x y = a*(d*dist x y)+(b*dist x y)*c by ring]
    exact add_le_add (mul_le_mul (hf _ hx) (hG x hx y hy) (abs_nonneg _) ha)
      (mul_le_mul (hF x hx y hy) (hg _ hy) (abs_nonneg _) (by positivity))

end Bound

/-- A bound of c M^k, with k an integer so that small scales can have
negative exponents. The assumption 1 ≤ M is retained for arithmetic. -/
def Cap (M : ℝ) (k : ℤ) (c : ℝ) (f : Scalar) : Prop := 1 ≤ M ∧ Bound (c * M^k) f

namespace Cap

variable {M c d : ℝ} {a b : ℤ} {f g : Scalar}

theorem weaken (h : Cap M a c f) (hab : a ≤ b) (hcd : c ≤ d) : Cap M b d f := by
  have hm := h.1
  have hM : 0 < M := by linarith
  have hc : 0 ≤ c := (nonneg_of_mul_nonneg_left h.2.nonneg (by positivity))
  exact ⟨hm,h.2.mono (mul_le_mul hcd (zpow_le_zpow_right₀ hm hab) (by positivity)
    (hc.trans hcd))⟩

theorem mul (h : Cap M a c f) (i : Cap M b d g) :
    Cap M (a+b) (c*d) (fun x => f x * g x) := by
  have hm := h.1
  refine ⟨hm, (h.2.mul i.2).mono ?_⟩
  rw [zpow_add₀ (by linarith : M ≠ 0)]
  exact le_of_eq (by ring)

theorem sq (h : Cap M a c f) : Cap M (a+a) (c*c) (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem add (h : Cap M a c f) (i : Cap M a d g) :
    Cap M a (c+d) (fun x => f x + g x) :=
  ⟨h.1,by rw [add_mul]; exact h.2.add i.2⟩

theorem neg (h : Cap M a c f) : Cap M a c (fun x => -f x) := ⟨h.1,h.2.neg⟩

theorem sub (h : Cap M a c f) (i : Cap M a d g) :
    Cap M a (c+d) (fun x => f x - g x) :=
  ⟨h.1,by rw [add_mul]; exact h.2.sub i.2⟩

theorem half (h : Cap M a c f) : Cap M a (c/2) (fun x => f x / 2) := by
  have t := h.2.mul (Bound.const (show |(2:ℝ)⁻¹| ≤ 1/2 by norm_num))
  refine ⟨h.1,?_⟩
  rw [show c / 2 * M^a = (c*M^a)*(1/2) by ring]
  simpa only [div_eq_mul_inv] using t

theorem num (h : 1 ≤ M) {x : ℝ} (hx : |x| ≤ c) : Cap M 0 c (fun _ => x) :=
  ⟨h, Bound.const (by simpa using hx)⟩

theorem unit (h : 1 ≤ M) {x : ℝ} (hx : |x| ≤ M) : Cap M 1 1 (fun _ => x) :=
  ⟨h, Bound.const (by simpa using hx)⟩

theorem proj (h : 1 ≤ M) (hf : ∀ x ∈ cube, |f x| ≤ 1/4)
    (hg : ∀ x y, |f x - f y| ≤ dist x y) : Cap M 0 1 f :=
  ⟨h,1/4,1,by norm_num,by norm_num,by norm_num,hf,fun x _ y _ => by simpa using hg x y⟩

theorem coord₁ (h : 1 ≤ M) : Cap M 0 1 (fun x => x.1) :=
  proj h (fun _ hx => (coords hx).1) (fun x y => (dist_coords x y).1)

theorem coord₂ (h : 1 ≤ M) : Cap M 0 1 (fun x => x.2.1) :=
  proj h (fun _ hx => (coords hx).2.1) (fun x y => (dist_coords x y).2.1)

theorem coord₃ (h : 1 ≤ M) : Cap M 0 1 (fun x => x.2.2.1) :=
  proj h (fun _ hx => (coords hx).2.2.1) (fun x y => (dist_coords x y).2.2.1)

theorem coord₄ (h : 1 ≤ M) : Cap M 0 1 (fun x => x.2.2.2) :=
  proj h (fun _ hx => (coords hx).2.2.2) (fun x y => (dist_coords x y).2.2.2)

theorem zero (h : Cap M 0 c f) : Bound c f := by simpa using h.2

theorem value (h : Cap M a c f) {x : Chart} (hx : x ∈ cube) : |f x| ≤ c*M^a :=
  h.2.value hx

end Cap
end FreeLines.Explicit
