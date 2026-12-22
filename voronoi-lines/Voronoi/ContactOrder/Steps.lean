import Voronoi.ContactOrder.Support

/-!
# Lengths, feet and normals along a list of wins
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

namespace ListData
theorem D_eq (P : ListData S b K) (e : Edge S) (a : Bool) :
    ‖P.Q e (!a)-P.Q e a‖ = P.D e := by
  cases a
  · rfl
  · exact norm_sub_rev _ _

theorem V_eq (P : ListData S b K) (e) (k) (a) :
    P.V e k a = P.X e k-P.Y e-(P.r1 e k-P.r0 e) • P.N e a := rfl

theorem travel (P : ListData S b K) (e) (k) (a) :
    P.X e k-P.Y e = P.V e k a+(P.r1 e k-P.r0 e) • P.N e a := (sub_add_cancel _ _).symm

namespace Valid
variable (u : P.Valid H L)
include u

theorem start (h : e ∈ H) : P.r0 e ∈ Set.Icc (1:ℝ) 2 := u.band _ (u.core _ h).mem
theorem later (h : e ∈ H) (k) : P.r1 e k ∈ Set.Icc (1:ℝ) 2 :=
  u.band _ (u.outer _ h k).mem
theorem pos (h : e ∈ H) : 0 < P.r0 e := zero_lt_one.trans_le (u.start h).1

theorem center (h : e ∈ H) (a) : P.Y e = P.Q e a + P.r0 e • P.N e a :=
  ContactOrder.center (u.core _ h).mem _
theorem unit (h : e ∈ H) (a) : ‖P.N e a‖ = 1 :=
  norm_normal (u.core _ h).mem ((u.core _ h).inc a)
theorem bound (h : e ∈ H) (k) (a) :
    ‖S.Q (P.next e k) (site e a)-P.Q e a‖ ≤ ‖P.V e k a‖ :=
  (offsets (u.core _ h).mem (u.outer _ h k).mem _).1

theorem short (h : e ∈ H) (k) (a) :
    P.r1 e k*‖normal S (P.next e k) (site e a)-P.N e a‖ ≤ ‖P.V e k a‖ :=
  (offsets (u.core _ h).mem (u.outer _ h k).mem _).2

theorem positive (h : e ∈ H) : 0 < P.D e := by
  have v := (u.core _ h).direct true
  exact norm_sub_pos_iff.mpr (different v)

theorem chord (h : e ∈ H) : P.D e ≤ 4 := by
  have v := (u.core _ h).direct true
  have l : P.D e ≤ S.d (P.base e) := by
    simpa only [dist_eq_norm] using
      (S.s.mark _ v.mem).spread _ v.left _ v.right
  have a : S.r (P.base e) ≤ 2 := (u.start h).2
  linarith only [l,a,(S.s.mark _ v.mem).cap]

theorem normal_delta (h : e ∈ H) (a) :
    P.Q e (!a)-P.Q e a = P.r0 e • (P.N e a - P.N e (!a)) := by
  rw [smul_sub,eq_sub_of_add_eq' (u.center h a).symm,eq_sub_of_add_eq' (u.center h (!a)).symm]
  abel

theorem norm_delta (h : e ∈ H) (a) :
    P.r0 e * ‖P.N e a-P.N e (!a)‖ = P.D e := by
  rw [← P.D_eq e a,u.normal_delta h,norm_smul,Real.norm_eq_abs,abs_of_pos (u.pos h)]

theorem across (h : e ∈ H) (a) : ‖P.N e a-P.N e (!a)‖ ≤ P.D e :=
  (le_mul_of_one_le_left (norm_nonneg _) (u.start h).1).trans_eq (u.norm_delta h a)

theorem altitude (h : e ∈ H) (a) :
    2*P.r0 e * inner ℝ (P.N e a) (P.Q e (!a)-P.Q e a) = (P.D e)^2 :=
  (chord_alt ((u.core _ h).direct a)).trans (congrArg (·^2) (P.D_eq e a))

theorem alt_move (h : e ∈ H) (k) (a) :
    |inner ℝ (P.V e k a) (P.N e a)| ≤ ‖P.V e k a‖^2 := by
  let z := ‖normal S (P.next e k) (site e a)-P.N e a‖
  have d := u.short h k a
  have s : 0 ≤ z := norm_nonneg _
  have t : z ≤ ‖P.V e k a‖ := (le_mul_of_one_le_left s (u.later h k).1).trans d
  have eq : inner ℝ (P.V e k a) (P.N e a) = -(P.r1 e k*z^2)/2 :=
    normal_dot (u.core _ h).mem (u.outer _ h k).mem ((u.core _ h).inc a)
      ((u.outer _ h k).inc a)
  have p := zero_lt_one.trans_le (u.later h k).1
  rw [eq,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ P.r1 e k*z^2),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul d t s (norm_nonneg _),sq_nonneg ‖P.V e k a‖]

end Valid
end ListData

end
end Voronoi.ContactOrder
