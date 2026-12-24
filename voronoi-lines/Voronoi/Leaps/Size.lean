import Voronoi.Leaps.Pair

/-!
# The small width and direction gap needed at the first appearance
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}

theorem budget (h : 0 < H) (d : 1 ≤ R) {p q : ℝ} (n : 0 ≤ q)
    (u : 10^20*R^8*p ≤ 1) (v : 10^20*R^8*q ≤ H) :
    2*(10^11*(100*R^2)^3 * (p*(4*(R^2*H)) + q)) ≤ H := by
  have b : 1 ≤ R^2 := by nlinarith only [d]
  have z : 10^20*R^6*q ≤ 10^20*R^8*q := by
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ R^6*q by positivity)]
  linarith only [mul_le_mul_of_nonneg_right u h.le,v,z,h]

def Tiny (S : Sample R3 χ) (a : Finset S.label → ℝ) (i : Finset S.label) (x y : S.label) :=
  let Z := 1/a i
  10^220*Z^16*Bundle.gap (S.L x).u (S.L y).u ≤ 1 ∧
  10^220*Z^16*Powers.width S i x y ≤ a i*S.d i

/-- With h at the first mark as the unit, use R = 10^25 Q². -/
theorem first (p : Row S a w O i x y) (m : Measurements S a t)
    (tiny : Tiny S a i x y) (h : H = a i*S.d i) (r : R = 10^25*(1/a i)^2) :
    0 < H ∧ 1 ≤ R ∧ S.d i ≤ R*H ∧ R*H = 10^25*t i ∧
    2*(10^11*(100*R^2)^3 * error S i x y H R) ≤ H := by
  have d := S.positive_d _ p.hit.mem
  have v := m.pa _ p.hit.mem
  have c := m.pt _ p.hit.mem
  have l : a i ≤ 1 := by
    apply le_of_mul_le_mul_right _ d
    rw [one_mul]
    exact p.low.trans p.high
  have s : 1 ≤ 1/a i := (le_div_iff₀ v).mpr (by linarith only [l])
  have e : 0 < H := h.symm ▸ mul_pos v d
  have z : 1 ≤ R := by rw [r]; nlinarith only [s]
  have x₀ : R*H = 10^25*t i := by
    rw [h,r,m.size _ p.hit.mem]
    field_simp
  refine ⟨e,z,?_,x₀,budget e z ((norm_nonneg _).trans (le_max_left ..)) ?_ ?_⟩
  · rw [x₀,m.size _ p.hit.mem]
    linarith only [mul_le_mul_of_nonneg_left l c.le,c]
  · rw [r]
    convert tiny.1 using 1
    ring
  rw [h,r]
  convert tiny.2 using 1
  ring

end
end Voronoi.Leaps
