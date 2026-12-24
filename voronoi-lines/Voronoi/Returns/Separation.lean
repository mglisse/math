import Voronoi.Paths.Measurements

/-!
# Distances to two winning lines away from their contacts
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

/-- The distance to the second line at a new point is controlled by its
distance to the first, the width and the tilt at the original mark. -/
theorem move (A B : Site R3) (g : ‖B.u-A.u‖ ≤ θ)
    (p : ‖B.residual (A.foot X)‖ ≤ d) (Q : R3) :
    ‖B.residual Q‖ ≤ ‖A.residual Q‖ + θ*‖Q-A.foot X‖ + d := by
  have v := Bundle.projection B.unit A.unit (Q-A.foot X)
  rw [Bundle.residual] at v
  have l := norm_add_le (Height.h B.u (Q-A.foot X)) (Height.h B.u (A.foot X-B.foot X))
  rw [← map_add,sub_add_sub_cancel,Bundle.residual,Bundle.residual] at l
  exact l.trans (add_le_add (v.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right g (norm_nonneg _)))) p)

theorem shift (p : Measurements S a t) (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) (Q : R3) :
    ‖(S.L y).residual Q‖ ≤ ‖(S.L x).residual Q‖ +
      (6*a i)*‖Q-S.Q i x‖ + a i*S.d i := by
  obtain ⟨N,hn,z⟩ := p.direction mi
  have d : ‖((S.L y).face N).u-((S.L x).face N).u‖ ≤ 6*a i := by
    have l := norm_sub_le_norm_sub_add_norm_sub ((S.L y).face N).u N ((S.L x).face N).u
    rw [norm_sub_rev N,Bundle.face_gap _ hn,Bundle.face_gap _ hn] at l
    linarith only [l,z x mx,z y my]
  have v := move (X:=S.X i) _ _ d ((p.face N).band _ mi |>.2 _ my _ mx) Q
  simp only [Site.residual,((S.L x).face_same N).foot,((S.L y).face_same N).foot] at v
  exact v

end
end Voronoi.Returns
