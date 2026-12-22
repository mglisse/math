import Voronoi.ContactOrder.Feet

/-!
# Relating normal-corrected displacement to the angular coordinate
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

theorem shifted (k a) :
    ‖P.X e k-O-P.r1 e k • N-P.V e k a‖ ≤ ‖P.V e k a‖/100 := by
  have eq : P.X e k-O-P.r1 e k • N-P.V e k a =
      P.Q e a-O+P.r1 e k • (P.N e a-N) := by
    rw [P.V_eq,u.center v a,smul_sub,sub_smul]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  obtain ⟨l,g⟩ := c.close_easy u v k a
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (u.later v k).1)]
  linarith only [l,mul_le_mul (u.later v k).2 g (norm_nonneg _) (by norm_num),u.cost v k a]

theorem slant (k) (a) (cap : P.A.hi k ≤ δ/100) :
    |Height.z N (P.V e k a)| ≤ ‖P.V e k a‖/10 := by
  let W := P.V e k a
  have t := mul_le_mul_of_nonneg_right (c.close_easy u v k a).2 (norm_nonneg W)
  have f := abs_real_inner_le_norm W (P.N e a-N)
  rw [inner_sub_right] at f
  have g : ‖W‖^2 ≤ ‖W‖/100 := by
    have d : ‖W‖ ≤ 1/100 := by linarith only [cap,c.small,(u.length _ v k a).2]
    linarith only [mul_le_mul_of_nonneg_right d (norm_nonneg W)]
  have l := u.alt_move v k a
  rw [alt,real_inner_comm,abs_le]
  change - (‖W‖/10) ≤ inner ℝ W N ∧ inner ℝ W N ≤ ‖W‖/10
  change |inner ℝ W (P.N e a)| ≤ ‖W‖^2 at l
  change ‖P.N e a-N‖*‖W‖ ≤ ‖W‖/1000*‖W‖ at t
  constructor <;> linarith only [(abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp f).1,
    (abs_le.mp f).2,t,g,norm_nonneg W]

theorem projected (k) (a) (cap : P.A.hi k ≤ δ/100) :
    ‖P.V e k a‖/2 ≤ ‖Height.h N (P.X e k-O)‖ ∧
    ‖Height.h N (P.X e k-O)‖ ≤ 2*‖P.V e k a‖ ∧
    Height.z N (P.X e k-O) ∈ Set.Icc (1/2:ℝ) 3 := by
  let W := P.V e k a
  let X := P.X e k-O
  have l := (abs_le.mp ((z_bound c.unit _).trans (c.shifted u v k a)))
  have d : Height.z N N = 1 := by rw [alt,real_inner_self_eq_norm_sq,c.unit,one_pow]
  simp only [map_sub,map_smul,d,smul_eq_mul,mul_one] at l
  have g := c.slant u v k a cap
  have b : Height.z N X ∈ Set.Icc (1/2:ℝ) 3 := by
    dsimp only [X]
    constructor <;> rw [map_sub] <;> linarith only [l.1,l.2,(abs_le.mp g).1,(abs_le.mp g).2,
      (u.later v k).1,(u.later v k).2,cap,(u.length _ v k a).2,c.small]
  have z : Height.h N N = 0 := by rw [horizontal,d,one_smul,sub_self]
  have f : ‖Height.h N X-W + Height.z N W • N‖ ≤ ‖W‖/100 := by
    have r := (h_bound c.unit _).trans (c.shifted u v k a)
    rw [map_sub,map_sub,map_smul,z,smul_zero,sub_zero,horizontal N (P.V e k a),
      sub_sub_eq_add_sub,add_sub_right_comm] at r
    exact r
  have i : ‖Height.h N X-W‖ ≤ ‖W‖/100 + ‖W‖/10 := by
    have m := norm_sub_le (Height.h N X-W + Height.z N W • N) (Height.z N W • N)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,c.unit,mul_one] at m
    exact m.trans (add_le_add f g)
  have q := abs_le.mp ((abs_norm_sub_norm_le (Height.h N X) W).trans i)
  refine ⟨?_,?_,b⟩
  · change ‖W‖/2 ≤ ‖Height.h N X‖
    linarith only [q.1,norm_nonneg W]
  · change ‖Height.h N X‖ ≤ 2*‖W‖
    linarith only [q.2,norm_nonneg W]

end Cluster
end
end Voronoi.ContactOrder
