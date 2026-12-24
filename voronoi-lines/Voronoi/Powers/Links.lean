import Voronoi.Powers.Tally

/-!
# One chord controls its two directions
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs

theorem projected_gap (u : ‖U‖ = 1) (v : ‖V‖ = 1) :
    Bundle.gap U V ≤ 2*‖Height.h U V‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Bundle.gap_sq u v]
  have z := Height.normSq u V
  rw [v,Height.alt,← sq_abs (inner ℝ U V)] at z
  have b : |inner ℝ U V| ≤ 1 := by
    simpa only [u,v,one_mul] using abs_real_inner_le_norm U V
  linarith only [z,b,mul_le_of_le_one_left (abs_nonneg (inner ℝ U V)) b,sq_nonneg ‖Height.h U V‖]

theorem inclined (u : ‖U‖ = 1) (p : 0 < ‖Z‖) :
    Bundle.gap U (Frame.direction Z)*‖Z‖ ≤ 2*‖Height.h U Z‖ := by
  have h := mul_le_mul_of_nonneg_right (projected_gap u (Frame.dir_unit p)) p.le
  have e : ‖Height.h U Z‖ = ‖Height.h U (Frame.direction Z)‖*‖Z‖ := by
    calc
      _ = ‖Height.h U (‖Z‖ • Frame.direction Z)‖ := by rw [← Frame.dir_eq p]
      _ = _ := by rw [map_smul,norm_smul,Real.norm_of_nonneg p.le,mul_comm]
  rw [e,← mul_assoc]
  exact h

theorem gap_length (f : S.Hit i x y) :
    Bundle.gap (S.L x).u (S.L y).u * length S i x y ≤ 4*width S i x y := by
  let Z := S.Q i y-S.Q i x
  have p : 0 < ‖Z‖ := length_pos f
  let V := Frame.direction Z
  have u := Frame.dir_unit p
  have e := (S.L x).face_same V
  have z := (S.L y).face_same V
  have eq := Bundle.gap_change ((S.L x).face V).unit ((S.L y).face V).unit
    (S.L x).unit (S.L y).unit (by rw [e.angle,real_inner_comm,z.angle,real_inner_comm])
  rw [← eq]
  have b := norm_sub_le_norm_sub_add_norm_sub ((S.L x).face V).u V ((S.L y).face V).u
  rw [norm_sub_rev V,Bundle.face_gap _ u,Bundle.face_gap _ u] at b
  refine (mul_le_mul_of_nonneg_right (Bundle.gap_le.trans b) p.le).trans ?_
  have l := inclined (S.L x).unit p
  have r := inclined (S.L y).unit p
  have a : ‖Height.h (S.L x).u Z‖ ≤ width S i x y := by
    rw [show Z = _ - _ from rfl,Stations.projected S i x]
    exact le_max_left ..
  have d : ‖Height.h (S.L y).u Z‖ ≤ width S i x y := by
    rw [show Z = -(S.Q i x-S.Q i y) by exact (neg_sub ..).symm,map_neg,norm_neg,
      Stations.projected S i y]
    exact le_max_right ..
  linarith only [l,r,a,d]

theorem residual (f : S.Hit i x y) (m : z ∈ i) :
    ‖side S i y z‖ ≤ ‖side S i x z‖ +
      Bundle.gap (S.L x).u (S.L y).u*S.d i + width S i x y := by
  let A := (S.L y).face (S.L x).u
  have h : ‖A.u-(S.L x).u‖ ≤ Bundle.gap (S.L y).u (S.L x).u :=
    (Bundle.face_gap (S.L y) (S.L x).unit).le
  have v := Returns.move (X:=S.X i) (d:=‖A.residual (S.Q i x)‖)
    (S.L x) A h le_rfl (S.Q i z)
  have e : ∀ Q, A.residual Q = (S.L y).residual Q := by
    intro Q
    rw [Site.residual,Site.residual]
    exact congrArg (Q - ·) (((S.L y).face_same (S.L x).u).foot _)
  rw [e,e,symmetry S y x] at v
  exact v.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Aspect.span f.mem f.left m)
      (Bundle.gap_nonneg ..))) (le_max_right ..))

end
end Voronoi.Powers
