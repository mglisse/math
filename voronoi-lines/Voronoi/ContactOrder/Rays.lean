import Voronoi.ContactOrder.Short

/-!
# Unit directions of chords and displacements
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
def chordDir (P : ListData S b K) (e : Edge S) (a : Bool) :=
  Frame.direction (P.Q e (!a)-P.Q e a)
def ray (P : ListData S b K) (e : Edge S) (k) (a) :=
  Frame.direction (P.V e k a)

theorem reverse (P : ListData S b K) (e a) : P.chordDir e (!a) = -P.chordDir e a := by
  rw [chordDir,chordDir,Bool.not_not,Frame.direction,Frame.direction,norm_sub_rev,
    ← smul_neg,neg_sub]

namespace Valid
variable (u : P.Valid H L)
include u

theorem unit_chord (h : e ∈ H) (a) : ‖P.chordDir e a‖ = 1 :=
  Frame.dir_unit ((u.positive h).trans_eq (P.D_eq e a).symm)

theorem unit_ray (h : e ∈ H) (k a) : ‖P.ray e k a‖ = 1 := Frame.dir_unit (u.cost h k a)

theorem chord_eq (h : e ∈ H) (a) : P.Q e (!a)-P.Q e a = P.D e • P.chordDir e a :=
  (Frame.dir_eq ((u.positive h).trans_eq (P.D_eq e a).symm)).trans
    (congrArg (· • P.chordDir e a) (P.D_eq e a))

theorem ray_eq (h : e ∈ H) (k a) : P.V e k a = ‖P.V e k a‖ • P.ray e k a :=
  Frame.dir_eq (u.cost h k a)

theorem rise (h : e ∈ H) (a) : 2*inner ℝ (P.N e a) (P.chordDir e a) = P.D e/P.r0 e := by
  have t := u.altitude h a
  rw [u.chord_eq h,real_inner_smul_right] at t
  rw [eq_div_iff (u.pos h).ne']
  apply mul_right_cancel₀ (u.positive h).ne'
  linarith only [t]

theorem same_edge (h : e ∈ H) (k a) : ‖P.V e k (!a)‖ ≤ 9 * ‖P.V e k a‖ := by
  have x := (u.outer _ h k).direct (!a)
  have y := (u.core _ h).direct (!a)
  have p := compare x y u.band
  rw [Bool.not_not] at p
  have v := (measured y.mem x.mem (site e (!a)) u.band).2
  have w := (measured y.mem x.mem (site e a) u.band).1
  unfold V
  linarith only [p,v,w]

theorem motion_gap (h : e ∈ H) (k a) :
    ‖P.V e k (!a)-P.V e k a‖ * P.r0 e = |P.r1 e k-P.r0 e| * P.D e := by
  rw [P.V_eq,P.V_eq,sub_sub_sub_cancel_left,← smul_sub,norm_smul,Real.norm_eq_abs,
    ← u.norm_delta h a]
  ring

theorem radius_gap (h : e ∈ H) (k a) :
    |P.r1 e k-P.r0 e| * P.D e ≤ 20 * ‖P.V e k a‖ := by
  rw [← u.motion_gap h k a]
  have v : ‖P.V e k (!a)-P.V e k a‖ ≤ 10*‖P.V e k a‖ := by
    linarith only [norm_sub_le (P.V e k (!a)) (P.V e k a),u.same_edge h k a]
  exact (mul_le_mul v (u.start h).2 (u.pos h).le (by positivity)).trans_eq (by ring)

end Valid
end ListData

end
end Voronoi.ContactOrder
