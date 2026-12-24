import Voronoi.Returns.Bearing

/-!
# Two nearby transverse directions bound a turn from both sides
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t h w g : Finset S.label → ℝ}
open Breadth Paths

def side (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  (S.L x).residual (S.Q i y)

def ray (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  Frame.direction (side S i x y)

/-- One actual contact in each patch suffices. Comparing each contact
with the other ball supplies only an upper bound. Alignment of the two
rays recovers the missing lower bound. -/
theorem facing (nx : ‖X‖ = 1) (ny : ‖Y‖ = 1) (cap : ‖X-Y‖ ≤ 1) (m : ‖N‖ = 1)
    (a : inner ℝ N X = 0) (b : inner ℝ N Y = 0)
    (unit : ‖U‖ = 1) (orth : inner ℝ N U = 0) (near : ‖U-V‖ ≤ 1/64)
    (l : 0 ≤ inner ℝ X U) (l' : 0 ≤ inner ℝ Y V)
    (p : inner ℝ X U ≤ θ) (q : inner ℝ X V ≤ θ) (t : inner ℝ Y U ≤ θ) :
    ‖X-Y‖ ≤ 32*θ := by
  have est := (real_inner_le_norm (X-Y) (U-V)).trans
    (mul_le_mul_of_nonneg_left near (norm_nonneg _))
  simp only [inner_sub_left,inner_sub_right] at est
  have lower : |inner ℝ Y U| ≤ θ + ‖X-Y‖/64 := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [est,q,l,l']
    linarith only [t,norm_nonneg (X-Y)]
  have turn := Bundle.bearing (by norm_num : (0:ℝ) < 1) m unit.ge
    (by rw [orth,unit]; norm_num) nx ny cap
  rw [a,b,abs_zero,real_inner_comm X U,real_inner_comm Y U,abs_of_nonneg l] at turn
  linarith only [turn,p,lower,l,norm_nonneg (X-Y)]

theorem ray_unit (S : Sample R3 χ) (i : Finset S.label) (x y : S.label)
    (pos : 0 < ‖side S i x y‖) : ‖ray S i x y‖ = 1 := Frame.dir_unit pos

theorem ray_orth (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    inner ℝ (S.L x).u (ray S i x y) = 0 := by
  simp [ray,Frame.direction,side,real_inner_smul_right]

theorem ray_dot (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label)
    (pos : 0 < ‖side S i x y‖) :
    ‖side S i x y‖ * inner ℝ (normal S j x) (ray S i x y) =
      inner ℝ (normal S j x) (S.Q i y - S.Q j x) := by
  rw [← real_inner_smul_right,ray,← Frame.dir_eq pos]
  exact Stations.residual_dot S j x j _

end
end Voronoi.ShortPairs
