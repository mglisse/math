import Voronoi.ContactOrder.Rays

/-!
# The support comparison across two incident edges
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

namespace ListData.Valid
variable (u : P.Valid H L)
include u

theorem inward (h : e ∈ H) (p : i ∈ S.M) (x : site e a ∈ i)
    (fine : ‖S.Q i (site e a)-P.Q e a‖^2 ≤ t*P.D e) :
    2 * inner ℝ (S.X i-P.Y e) (P.chordDir e a) ≤ t := by
  have g : 2*inner ℝ (S.X i-P.Y e) (P.Q e (!a)-P.Q e a) ≤ t*P.D e :=
    (support_left ((u.core _ h).direct a) p x).trans fine
  rw [u.chord_eq h,real_inner_smul_right] at g
  apply le_of_mul_le_mul_right _ (u.positive h)
  linarith only [g]

theorem same_site (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (r : ℝ) (low : 0 ≤ r) (cap : r ≤ 2) :
    ‖(P.Q w a-P.Q e a)+r • (P.N w a-P.N e a)‖ ≤ 3*P.A.core := by
  obtain ⟨x,y⟩ := u.adjacent_at g h p.symm
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg low]
  linarith only [x,mul_le_mul cap y (norm_nonneg _) (by norm_num)]

theorem pressure (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (m : i ∈ S.M) (x : site w a ∈ i) {V : R3}
    (eq : S.X i = P.Q w a+S.r i • P.N w a+V)
    (fine : ‖S.Q i (site w a)-P.Q e a‖^2 ≤ t*P.D e) :
    2 * inner ℝ V (P.chordDir e a) + (S.r i-P.r0 e)*(P.D e/P.r0 e) ≤
      t+6*P.A.core := by
  let B := (P.Q w a-P.Q e a)+S.r i • (P.N w a-P.N e a)
  have f : S.X i-P.Y e = V + (S.r i-P.r0 e) • P.N e a + B := by
    unfold B
    rw [eq,u.center h a,smul_sub,sub_smul]
    abel
  have b : ‖B‖ ≤ 3*P.A.core := u.same_site h g p _ (S.positive_r _ m).le (u.band _ m).2
  have d := abs_real_inner_le_norm B (P.chordDir e a)
  rw [u.unit_chord h,mul_one] at d
  have same : site e a = site w a := congrArg Prod.fst p
  have y := u.inward (a:=a) h m (same.symm ▸ x) (t:=t) (by rwa [same])
  rw [f,inner_add_left,inner_add_left,real_inner_smul_left] at y
  rw [← u.rise h a]
  linarith only [(abs_le.mp d).1,y,b]

theorem between (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (near : P.A.core ≤ P.D e) : (P.r0 w-P.r0 e)*P.D e ≤ 14*P.A.core := by
  have r : S.X (P.base w) = P.Q w a+S.r (P.base w) • P.N w a+0 :=
    (u.center g a).trans (add_zero _).symm
  have b := u.pressure h g p (u.core _ g).mem ((u.core _ g).inc a) r (t:=P.A.core)
    ((pow_le_pow_left₀ (norm_nonneg _) (u.adjacent_at g h p.symm).1 2).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left near P.A.core_pos.le))
  rw [inner_zero_left,← mul_div_assoc] at b
  have m : (P.r0 w-P.r0 e)*P.D e / P.r0 e ≤ 7 * P.A.core := by
    unfold r0 at b ⊢
    linarith only [b]
  linarith only [(div_le_iff₀ (u.pos h)).mp m,
    mul_le_mul_of_nonneg_left (u.start h).2 P.A.core_pos.le]

end ListData.Valid
end
end Voronoi.ContactOrder
