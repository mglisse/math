import Voronoi.TransverseCap.Contact

/-!
# Motion of normals at a transverse observation
-/

namespace Voronoi.TransverseCap

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}

/-- No common origin is required. The transverse pair occurs only
at the first mark, and the second mark supplies a single contact. -/
def Modulus (A C : ℝ) :=
  ∀ {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label} {R : ℝ},
    i ∈ S.M → x ∈ i → j ∈ S.M → y ∈ j → Turn S i A →
    ‖normal S i x-normal S j y‖ ≤ 1 → R ≤ S.r i → R ≤ S.r j →
    R*‖normal S i x-normal S j y‖ ≤ C*(S.d i+‖S.Q j y-S.Q i x‖)

theorem modulus (p : 0 < A) : ∃ C : ℝ, 1 ≤ C ∧ Modulus A C := by
  obtain ⟨c,C,pc,tiny,big,low,small⟩ := constants p
  refine ⟨C,big,?_⟩
  rintro χ S i j x y R m mx n my ⟨u,mu,v,mv,a⟩ cap left right
  by_contra! h
  have pos : 0 < ‖normal S i x-normal S j y‖ := by
    have d := mul_pos (zero_lt_one.trans_le big)
      (add_pos_of_pos_of_nonneg (S.positive_d _ m) (norm_nonneg (S.Q j y-S.Q i x)))
    by_contra! w
    rw [le_antisymm w (norm_nonneg _),mul_zero] at h
    exact (h.trans d).false
  have r := a _ _ (norm_normal m mx) (norm_normal n my) cap
  have t {l} (e : l ∈ i) := contact m mx n my pc tiny low left right h e
  obtain ⟨l₁,l₂⟩ := t mu
  obtain ⟨r₁,r₂⟩ := t mv
  linarith only [r,pos,mul_le_mul_of_nonneg_right small pos.le,
    mul_le_mul_of_nonneg_left l₁ p.le,mul_le_mul_of_nonneg_left l₂ p.le,
    mul_le_mul_of_nonneg_left r₁ p.le,mul_le_mul_of_nonneg_left r₂ p.le]

theorem Modulus.compare (g : Modulus A C) (m : i ∈ S.M) (mx : x ∈ i)
    (n : j ∈ S.M) (my : y ∈ j) (u : Turn S i A)
    (cap : ‖normal S i x-normal S j y‖ ≤ 1) (pa : 1 ≤ K) (near : S.r j ≤ K*S.r i) :
    S.r j*‖normal S i x-normal S j y‖ ≤ K*C*(S.d i+‖S.Q j y-S.Q i x‖) := by
  have pk := zero_lt_one.trans_le pa
  have z := g m mx n my u cap ((div_le_iff₀' pk).mpr near)
    (div_le_self (S.positive_r _ n).le pa)
  rw [div_mul_eq_mul_div,div_le_iff₀' pk] at z
  exact z.trans_eq (by ring)

end
end Voronoi.TransverseCap
