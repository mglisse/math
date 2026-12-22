import Voronoi.ContactOrder.Opposite

/-!
# Small feet nearly agree on a narrow band of incident lengths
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

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem adjacent_chord (m : e ∈ H) (p : P.D f ≤ P.D e)
    (q : P.D e ≤ (1+θ)*P.D f) :
    ‖(P.Q e (!o)-P.Q e o)-(P.Q f (!o)-P.Q f o)‖ ≤ (θ+η)*P.D f := by
  rw [u.chord_eq m,u.chord_eq u.root]
  have v := norm_sub_le_norm_sub_add_norm_sub (P.D e • P.chordDir e o)
    (P.D f • P.chordDir e o) (P.D f • P.chordDir f o)
  rw [← sub_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr p),abs_of_pos (u.positive u.root),u.unit_chord m] at v
  linarith only [v,q,mul_le_mul_of_nonneg_left (u.axes o _ m _ u.root) (u.positive u.root).le]

theorem adjacent_normal (m : e ∈ H) (b : side (!o) f = side (!o) e) (p : P.D f ≤ P.D e)
    (q : P.D e ≤ (1+θ)*P.D f) :
    ‖P.N e o-P.N f o‖ ≤ (θ+17*η)*P.D f := by
  have t := u.adjacent_chord m p q
  rw [u.normal_delta m,u.normal_delta u.root] at t
  let V := P.r0 e • (P.N e o-P.N e (!o))-P.r0 f • (P.N f o-P.N f (!o))
  let U := (P.r0 f-P.r0 e) • (P.N f o-P.N f (!o))
  let W := P.r0 e • (P.N e (!o)-P.N f (!o))
  have eq : P.r0 e • (P.N e o-P.N f o) = V+U+W := by
    unfold V U W
    simp only [sub_smul,smul_sub]; abel
  have h : ‖U‖ ≤ 14*P.A.core := by
    unfold U
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (u.across u.root o) (abs_nonneg _)).trans
      (u.difference u.root m b le_rfl p)
  have l : ‖W‖ ≤ 2*P.A.core := by
    unfold W
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (u.pos m)]
    exact mul_le_mul (u.start m).2 (u.adjacent_at m u.root b.symm).2 (norm_nonneg _) (by norm_num)
  have y := le_mul_of_one_le_left (norm_nonneg (P.N e o-P.N f o)) (u.start m).1
  rw [← abs_of_pos (u.pos m),← Real.norm_eq_abs,← norm_smul,eq] at y
  change ‖V‖ ≤ _ at t
  linarith only [y,t,h,l,norm_add_le (V+U) W,norm_add_le V U,u.core_small]

theorem near_origin (m : e ∈ H) (b : side (!o) f = side (!o) e) (p : P.D f ≤ P.D e)
    (q : P.D e ≤ (1+θ)*P.D f) :
    AtZero P g.N (P.Q f o) e o ((θ+17*η)*P.D f) := by
  refine ⟨?_,by rw [u.axis]; exact u.adjacent_normal m b p q⟩
  have t := u.adjacent_chord m p q
  rw [sub_sub_sub_comm] at t
  have d := norm_sub_norm_le (P.Q e o-P.Q f o) (P.Q e (!o)-P.Q f (!o))
  rw [norm_sub_rev (P.Q e o-P.Q f o)] at d
  linarith only [d,t,(u.adjacent_at m u.root b.symm).1,u.core_small,P.A.core_pos]

end Scene

end
end Voronoi.ContactOrder
