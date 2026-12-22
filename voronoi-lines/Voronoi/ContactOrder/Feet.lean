import Voronoi.ContactOrder.Cluster

/-!
# A small foot forces the other foot to be small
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

variable {O N : R3} 
open Height

namespace Cluster
variable (c : Cluster P H O N δ) (u : P.Valid H L) (v : e ∈ H)
include c u v

theorem close_cost (k a) :
    ‖P.Q e a-O‖ ≤ δ*‖P.V e k a‖/1000 ∧ ‖P.N e a-N‖ ≤ δ*‖P.V e k a‖/1000 := by
  have t := (mul_le_mul (scale_le c.pos c.small) (u.length _ v k a).1
    (P.A.lo_pos k).le (show 0 ≤ δ/1000 by have := c.pos; positivity)).trans_eq
      (show δ/1000 * ‖P.V e k a‖ = δ*‖P.V e k a‖/1000 by ring)
  exact ⟨(c.close e v k a).trans t,(c.aim e v k a).trans t⟩

theorem close_easy (k a) :
    ‖P.Q e a-O‖ ≤ ‖P.V e k a‖/1000 ∧ ‖P.N e a-N‖ ≤ ‖P.V e k a‖/1000 := by
  obtain ⟨x,y⟩ := c.close_cost u v k a
  constructor <;> linarith only [x,y,mul_le_mul_of_nonneg_right c.small (norm_nonneg (P.V e k a))]

theorem upper (k a) :
    dist (S.Q (P.next e k) (site e a)) O ≤ 2*P.A.hi k := by
  rw [dist_eq_norm]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q (P.next e k) (site e a)) (P.Q e a) O,
    u.bound v k a,(c.close_easy u v k a).1,(u.length _ v k a).2,u.cost v k a]

theorem large (k) (l : 16 ≤ P.A.lo k) (a) :
    δ*(P.A.lo k/16)/4 ≤ dist (S.Q (P.next e k) (site e a)) O := by
  have z := norm_sub_le (normal S (P.next e k) (site e a)) (P.N e a)
  rw [u.unit v a,norm_normal (u.outer _ v k).mem ((u.outer _ v k).inc a)] at z
  have b := mul_le_mul (u.later v k).2 z (norm_nonneg _) (by norm_num)
  have f : ‖P.V e k a‖ ≤ ‖S.Q (P.next e k) (site e a)-P.Q e a‖ + 4 := by
    have d := resolve (u.core _ v).mem (u.outer _ v k).mem (site e a)
    unfold ListData.V
    rw [d]
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (S.positive_r _ (u.outer _ v k).mem)]
    exact b.trans_eq (by norm_num)
  rw [dist_eq_norm]
  have t := norm_sub_le_norm_sub_add_norm_sub (S.Q (P.next e k) (site e a)) O (P.Q e a)
  rw [norm_sub_rev O] at t
  linarith only [l,f,t,(u.length _ v k a).1,(c.close_easy u v k a).1,
    mul_le_mul_of_nonneg_right c.small (P.A.lo_pos k).le]

theorem both (k) (a) (low : dist (S.Q (P.next e k) (site e a)) O < δ*(P.A.lo k/16)/4) :
    ∀ q, dist (S.Q (P.next e k) (site e q)) O ≤ δ*‖P.V e k a‖/8 := by
  have p := u.cost v k a
  have n := c.pos
  have t0 := mul_le_mul_of_nonneg_left (u.length _ v k a).1 n.le
  have r : 0 < δ*‖P.V e k a‖ := mul_pos n p
  have w (q) : ‖P.Q e q-O‖ ≤ δ*‖P.V e k a‖/1000 := by
    linarith only [c.close e v k q,t0,mul_le_mul_of_nonneg_right
      (scale_le c.pos c.small) (P.A.lo_pos k).le]
  have m : ‖S.Q (P.next e k) (site e a)-P.Q e a‖ ≤ δ*‖P.V e k a‖/32 := by
    rw [dist_eq_norm] at low
    have d := norm_sub_le_norm_sub_add_norm_sub (S.Q (P.next e k) (site e a)) O (P.Q e a)
    rw [norm_sub_rev O] at d
    linarith only [d,w a,low,t0,r]
  have d := (c.chord e v k).trans
    (mul_le_mul_of_nonneg_left (u.length _ v k a).1 (scale_pos c.pos).le)
  have other := station_bound n c.small p (u.positive v).le d (u.station v k a)
    (norm_nonneg _) m
  intro q
  by_cases eq : q = a
  · subst q; linarith only [low,t0,r]
  have eq : q = !a := by cases q <;> cases a <;> first | rfl | exact (eq rfl).elim
  subst q
  rw [dist_eq_norm]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q (P.next e k) (site e (!a))) (P.Q e (!a)) O,
    w (!a),other,r]

end Cluster
end
end Voronoi.ContactOrder
