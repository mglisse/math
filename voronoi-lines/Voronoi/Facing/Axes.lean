import Voronoi.Breadth.Steps
import Voronoi.Exponent.GenericAxis

/-!
# A common frame through a contact of the core
-/

namespace Voronoi.Facing

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

def exchange (f : Frame R3) : Frame R3 where
  N := f.N
  T := f.e
  e := f.T
  normN := f.normN
  normT := f.norme
  norme := f.normT
  NT := f.Ne
  Ne := f.NT
  Te := f.eT
  split X := by rw [add_right_comm]; exact f.split X

/-- At the contact used for the normal, the direction of its line
is already perpendicular. Choose the sign of the third vector by V. -/
theorem axes (hi : i ∈ S.M) (hz : z ∈ i) (V : R3) :
    ∃ f : Frame R3, f.N = normal S i z ∧ f.e = (S.L z).u ∧ 0 ≤ inner ℝ f.T V := by
  obtain ⟨g,n,t,a⟩ := Frame.euclidean.with_axes (norm_normal hi hz) (S.L z).unit
    (by rw [real_inner_comm,normal_orth]) V
  exact ⟨exchange g,n,t,a⟩

theorem facing (p : Setup c ε η J) (e : ‖U-f.e‖ ≤ c) (near : ‖X-U‖ ≤ 1/4) :
    0 < inner ℝ X f.e := by
  have t := abs_real_inner_le_norm (X-f.e) f.e
  rw [inner_sub_left,f.ee,f.norme,mul_one] at t
  linarith only [(abs_le.mp t).1,norm_sub_le_norm_sub_add_norm_sub X U f.e,p.tiny,e,near]

end
end Voronoi.Facing
