import Voronoi.ContactOrder.Window

/-!
# Contacts starting close to the origin and their opposite partners
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}

structure AtZero (P : ListData S b K) (N O : R3) (e : Edge S) (a : Bool) (s : ℝ) : Prop where
  foot : ‖P.Q e a-O‖ ≤ s
  normal : ‖P.N e a-N‖ ≤ s

theorem AtZero.weaken (v : AtZero P N O e a s) (b : s ≤ t) : AtZero P N O e a t :=
  ⟨v.foot.trans b,v.normal.trans b⟩

theorem AtZero.tilt (v : AtZero P N O e a s) : |Height.z N (S.L (site e a)).u| ≤ s :=
  ContactOrder.tilt (i:=S.L (site e a)) (X:=P.Y e) (r:=P.r0 e) v.normal

theorem AtZero.shift (v : AtZero P N O e a s) (u : P.Valid H L) (m : e ∈ H) (l : w ∈ H)
    (p : side a e = side a w) : AtZero P N O w a (s+P.A.core) := by
  obtain ⟨x,y⟩ := u.adjacent_at l m p.symm
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (P.Q e a) _).trans (by linarith only [x,v.foot]),
    (norm_sub_le_norm_sub_add_norm_sub _ (P.N e a) _).trans (by linarith only [y,v.normal])⟩

/-- Axis oriented away from the specified end of the edge. -/
def axisFrom (g : Frame R3) (o a : Bool) : R3 := if o = a then g.e else -g.e

theorem axis_unit (g : Frame R3) (o a) : ‖axisFrom g o a‖ = 1 := by
  unfold axisFrom; split <;> simp [g.norme]

structure Partner (N E Q : R3) (d : ℝ) : Prop where
  size : ‖Q‖ ≤ 2*d
  front : 2/5*d ≤ inner ℝ E Q
  low : 1/5*d^2 ≤ Height.z N Q
  high : Height.z N Q ≤ d^2

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem reference : AtZero P g.N (P.Q f o) f o 0 := by
  constructor <;> simp [u.axis]

theorem either (a) : AtZero P g.N (P.Q f o) f a (P.D f) := by
  refine ⟨?_,by rw [u.axis]; exact u.normals u.root a o⟩
  rcases Bool.eq_or_eq_not a o with t|t
  · rw [t,sub_self,norm_zero]; exact (u.positive u.root).le
  rw [t,P.D_eq]

theorem direction (m : e ∈ H) (a) :
    1/2 ≤ inner ℝ (axisFrom g o a) (P.chordDir e a) := by
  rcases Bool.eq_or_eq_not a o with r|r
  · simpa only [r,axisFrom,if_true] using u.facing e m
  rw [r,P.reverse,axisFrom,if_neg (by cases o <;> decide),inner_neg_left,
    inner_neg_right,neg_neg]
  exact u.facing e m

theorem near_alt (m : e ∈ H) (v : AtZero P g.N (P.Q f o) e a s) :
    |Height.z g.N (P.Q e a-P.Q f o)| ≤ 2*s^2 := by
  have p := u.core _ u.root
  have q := u.core _ m
  have t := u.reference.weaken ((norm_nonneg _).trans v.foot)
  have x := altitude_gap p.mem (p.inc o) (u.start u.root).1 q.mem (q.inc a) (u.start m).1
    v.foot t.normal v.normal
  exact x.trans (by linarith only [sq_nonneg s])

theorem other_tilt (m : e ∈ H) (v : AtZero P g.N (P.Q f o) e a (P.D e/100)) :
    |Height.z g.N (S.L (site e (!a))).u| ≤ 2*P.D e := by
  refine ContactOrder.tilt (i:=S.L (site e (!a))) (X:=P.Y e) (r:=P.r0 e) ?_
  change ‖P.N e (!a)-g.N‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.N e a) _).trans
    (by linarith only [u.normals m (!a) a,v.normal,u.positive m])

theorem partner (m : e ∈ H) (v : AtZero P g.N (P.Q f o) e a (P.D e/100)) :
    Partner g.N (axisFrom g o a) (P.Q e (!a)-P.Q f o) (P.D e) := by
  let V := P.Q e (!a)-P.Q e a
  have l : ‖V‖ = P.D e := P.D_eq _ _
  have x : 1/2*P.D e ≤ inner ℝ (axisFrom g o a) V := by
    unfold V
    rw [u.chord_eq m,real_inner_smul_right,mul_comm]
    exact mul_le_mul_of_nonneg_left (u.direction m a) (u.positive m).le
  have y := abs_real_inner_le_norm (axisFrom g o a) (P.Q e a-P.Q f o)
  rw [axis_unit,one_mul] at y
  have z : 2*P.r0 e*inner ℝ (P.N e a) V = (P.D e)^2 := u.altitude m a
  have pos : 0 < inner ℝ (P.N e a) V :=
    pos_of_mul_pos_right (z.trans_gt (sq_pos_of_pos (u.positive m))) (by have := u.pos m; positivity)
  have t := abs_real_inner_le_norm (P.N e a-g.N) V
  rw [inner_sub_left,l] at t
  have d := t.trans (mul_le_mul_of_nonneg_right v.normal (u.positive m).le)
  have h := u.near_alt m v
  rw [← sub_add_sub_cancel (P.Q e (!a)) (P.Q e a) (P.Q f o)]
  change Partner _ _ (V+_) _
  constructor
  · exact (norm_add_le _ _).trans (by linarith only [v.foot,l,u.positive m])
  · rw [inner_add_right]
    linarith only [x,(abs_le.mp y).1,v.foot,u.positive m]
  · rw [map_add,alt g.N V]
    linarith only [z,(abs_le.mp d).2,(abs_le.mp h).1,sq_nonneg (P.D e),
      mul_le_mul_of_nonneg_right (u.start m).2 pos.le]
  · rw [map_add,alt g.N V]
    linarith only [z,(abs_le.mp d).1,(abs_le.mp h).2,sq_nonneg (P.D e),
      mul_le_mul_of_nonneg_right (u.start m).1 pos.le]

end Scene

end
end Voronoi.ContactOrder
