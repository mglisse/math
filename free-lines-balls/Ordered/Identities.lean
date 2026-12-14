import FreeLines.Construction

/-!
# An ordered set of off-axis balls

In this variant every off-axis ball can be the near one or the far one.
The angular scale is a, the reciprocal far station is r. The coordinate
d is r times the station of a center. We homogenize in d to handle balls
beyond the chosen two. No unbounded function is used in the limit.
-/

open Function
noncomputable section
namespace FreeLines.Ordered

def line (a r : ℝ) (z : Chart) : Chart :=
  (1 + a^2*z.1, a^2*r*z.2.1, a*z.2.2.1, a*r*z.2.2.2)

def slopeSq (a : ℝ) (z : Chart) := z.2.2.2^2 + a^2*z.2.1^2

/-- Homogenized polynomial. At h = 1 and d = r x it gives the residual
divided by a². At h = 0, d = 1 it gives the leading coefficient. -/
def poly (σ a r h d U T : ℝ) (z : Chart) :=
  h^2 * (2*σ*U + T^2 + a^2*U^2 +
    r^2*((z.2.2.2*(σ + a^2*U) - a^2*z.2.1*T)^2 - slopeSq a z)) +
  2*h*d*(σ*z.2.1 + T*z.2.2.2 + a^2*U*z.2.1) + d^2 * slopeSq a z

def row (x a r : ℝ) (z : Chart) :=
  poly 1 a r 1 (r*x) z.1 z.2.2.1 z

def disk (p a r h d : ℝ) (z : Chart) :=
  poly (-1) a r h d (z.1+p^2+1) (z.2.2.1-2*p) z

def diff (x y a r : ℝ) (z : Chart) :=
  2*(z.2.1 + z.2.2.1*z.2.2.2 + a^2*z.1*z.2.1) + r*(x+y)*slopeSq a z

/-- Use d for the near station ratio, and 1 for the far station ratio. -/
def system (L x p q a r d : ℝ) (z : Chart) : Chart :=
  (row x a r z, diff x (x+L) a r z, disk p a r 1 d z + row x a r z,
    disk q a r 1 1 z + row x a r z + diff x (x+L) a r z)

theorem row_eq (x a r : ℝ) (z : Chart) :
    residual (line a r z) (axisCenter x) = a^2 * row x a r z := by
  change test (a^2*r*z.2.1) (a*r*z.2.2.2) (1+a^2*z.1+a^2*r*z.2.1*x-0)
    (a*z.2.2.1+a*r*z.2.2.2*x-0) = _
  unfold test row poly slopeSq
  ring

theorem disk_eq (x p a r : ℝ) (z : Chart) :
    residual (line a r z) (leftCenter a x p) = a^2 * disk p a r 1 (r*x) z := by
  change test (a^2*r*z.2.1) (a*r*z.2.2.2) (1+a^2*z.1+a^2*r*z.2.1*x-(2-a^2*(p^2+1)))
    (a*z.2.2.1+a*r*z.2.2.2*x-2*a*p) = _
  unfold test disk poly slopeSq
  ring

theorem hom (p a r h d : ℝ) (z : Chart) :
    h^2 * disk p a r 1 d z = disk p a r h (h*d) z := by
  unfold disk poly
  ring

theorem diff_eq (x y a r : ℝ) (z : Chart) :
    residual (line a r z) (axisCenter y) - residual (line a r z) (axisCenter x) =
    ((y-x)*a^2*r) * diff x y a r z := by
  rw [row_eq, row_eq]
  unfold row poly diff
  ring

theorem row_factor {L x p q a r d : ℝ} {z : Chart} (h : system L x p q a r d z = 0) (y : ℝ) :
    residual (line a r z) (axisCenter y) =
      a^2 * r^2 * slopeSq a z * (y-x)*(y-(x+L)) := by
  have h₁ : row x a r z = 0 := congrArg Prod.fst h
  have h₂ : diff x (x+L) a r z = 0 := congrArg (fun m : Chart => m.2.1) h
  have e : diff x y a r z = r*(y-(x+L))*slopeSq a z := by
    rw [← sub_zero (diff x y a r z), ← h₂]
    unfold diff
    ring
  have g := diff_eq x y a r z
  rw [row_eq x, h₁, mul_zero, sub_zero, e] at g
  rw [g]
  ring

def combine (L a r : ℝ) (g : Chart) : Chart :=
  (g.1/a^2, (g.2.1-g.1)/(L*a^2*r), (g.2.2.1+g.1)/a^2,
    (g.2.2.2+g.1)/a^2 + (g.2.1-g.1)/(L*a^2*r))

private theorem combine_zero {L a r : ℝ} (hL : L ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0) (g : Chart)
    (h : combine L a r g = 0) : g = 0 := by
  simp only [combine, Prod.mk_eq_zero, div_eq_zero_iff, mul_eq_zero,
    hL, hr, pow_ne_zero _ ha, or_false] at h
  obtain ⟨e,f,i,j⟩ := h
  rw [e, sub_zero] at f
  rw [e, add_zero] at i
  rw [f,e,sub_zero,zero_div,add_zero,add_zero] at j
  exact Prod.ext e (Prod.ext f (Prod.ext i ((div_eq_zero_iff.mp j).resolve_right (pow_ne_zero _ ha))))

variable {ι : Type*} {P : ι → Space} {k : Quad ι} {L x p q a r d u v : ℝ} {z : Chart}

private theorem system_eq (hL : L ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0)
    (hu : r*u = d) (hv : r*v = 1)
    (h₁ : P k.1 = axisCenter x) (h₂ : P k.2.1 = axisCenter (x+L))
    (h₃ : P k.2.2.1 = leftCenter a u p) (h₄ : P k.2.2.2 = leftCenter a v q) :
    system L x p q a r d = combine L a r ∘ equations k P ∘ line a r := by
  funext y
  simp only [comp_apply, combine, equations, four, h₁, h₂, h₃, h₄]
  rw [diff_eq, row_eq, disk_eq, disk_eq, hu, hv, add_sub_cancel_left]
  simp only [system, ← mul_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha),
    mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero hL (pow_ne_zero 2 ha)) hr)]

theorem contacts (hL : L ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0)
    (hu : r*u = d) (hv : r*v = 1)
    (h₁ : P k.1 = axisCenter x) (h₂ : P k.2.1 = axisCenter (x+L))
    (h₃ : P k.2.2.1 = leftCenter a u p) (h₄ : P k.2.2.2 = leftCenter a v q)
    (hz : system L x p q a r d z = 0) (reg : Regular (system L x p q a r d) z) :
    equations k P (line a r z) = 0 ∧ Regular (equations k P) (line a r z) := by
  rw [system_eq hL ha hr hu hv h₁ h₂ h₃ h₄] at hz reg
  refine ⟨combine_zero hL ha hr _ hz, reg.middle ?_ ?_ ?_⟩
  · unfold combine
    fun_prop
  · exact (equations_at_smooth _ _).differentiable one_ne_zero _
  · unfold line
    fun_prop

theorem system_zero (L x p q : ℝ) :
    system L x p q 0 0 0 = fun z =>
      (2*z.1+z.2.2.1^2, 2*(z.2.1+z.2.2.1*z.2.2.2), 2*((z.2.2.1-p)^2-1),
        (z.2.2.2+2*(z.2.2.1-q))^2-2*(z.2.2.1-q)^2-2) := by
  funext z
  unfold system row diff disk poly slopeSq
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring

end FreeLines.Ordered
