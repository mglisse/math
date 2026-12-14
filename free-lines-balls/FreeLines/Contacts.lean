import FreeLines.Vertex
import FreeLines.Scaling

/-!
# Back to the original tangency equations
-/

open Function
noncomputable section
namespace FreeLines

/-- Linear recombination of the four polynomial residuals when s is nonzero.
The order of the contacts is the two axial centers, then the left and far centers. -/
def combine (L s : ℝ) (d : Chart) : Chart :=
  (d.1/s^2, (d.2.1-d.1)/(L*s^3), (d.2.2.1+d.1)/s^2, d.2.2.2)

private theorem combine_zero {L s : ℝ} (hL : L ≠ 0) (hs : s ≠ 0) (d : Chart) :
    combine L s d = 0 ↔ d = 0 := by
  simp only [combine, Prod.mk_eq_zero, div_eq_zero_iff, mul_eq_zero,
    hL, pow_ne_zero _ hs, or_false]
  constructor
  · rintro ⟨h, e, f, g⟩
    rw [h, sub_zero] at e
    rw [h, add_zero] at f
    exact Prod.ext h (Prod.ext e (Prod.ext f g))
  · intro hd
    simp [hd]

variable {ι : Type*} {P : ι → Space} {k : Quad ι} {L x r p q s : ℝ} {z : Chart}

private theorem normalized_eq (hL : L ≠ 0) (hs : s ≠ 0)
    (h₁ : P k.1 = axisCenter x) (h₂ : P k.2.1 = axisCenter (x+L))
    (h₃ : P k.2.2.1 = leftCenter s r p) (h₄ : P k.2.2.2 = farCenter s q) :
    normalized L x r p q s = combine L s ∘ equations k P ∘ scale s := by
  funext y
  simp only [comp_apply, combine, equations, four, h₁, h₂, h₃, h₄]
  rw [residual_difference, residual_axis, residual_left, residual_far hs, add_sub_cancel_left]
  simp only [normalized, ← mul_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs),
    mul_div_cancel_left₀ _ (mul_ne_zero hL (pow_ne_zero 3 hs))]

theorem contacts (hL : L ≠ 0) (hs : s ≠ 0)
    (h₁ : P k.1 = axisCenter x) (h₂ : P k.2.1 = axisCenter (x+L))
    (h₃ : P k.2.2.1 = leftCenter s r p) (h₄ : P k.2.2.2 = farCenter s q)
    (hz : normalized L x r p q s z = 0) (reg : Regular (normalized L x r p q s) z) :
    equations k P (scale s z) = 0 ∧ Regular (equations k P) (scale s z) := by
  rw [normalized_eq hL hs h₁ h₂ h₃ h₄] at hz reg
  refine ⟨(combine_zero hL hs _).mp hz, reg.middle ?_ ?_ ?_⟩
  · unfold combine
    fun_prop
  · exact (equations_at_smooth _ _).differentiable one_ne_zero _
  · unfold scale
    fun_prop

end FreeLines
