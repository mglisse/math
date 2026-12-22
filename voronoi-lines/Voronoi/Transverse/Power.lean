import Voronoi.Transverse.Angles

/-!
# A station estimate symmetric in two marks
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b q a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

def view (S : Sample R3 χ) (i : Finset S.label) := Frame.direction (S.X i)
def aperture (S : Sample R3 χ) (i : Finset S.label) := S.d i / ‖S.X i‖
def mass (S : Sample R3 χ) (i : Finset S.label) := S.d i * aperture S i
def aim (S : Sample R3 χ) (i : Finset S.label) (x : S.label) :=
  |inner ℝ (S.L x).u (view S i)|

structure Pose (S : Sample R3 χ) (i : Finset S.label) : Prop where
  mem : i ∈ S.M
  length : 0 < ‖S.X i‖
  size : ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*S.d i

namespace Pose
variable (h : Pose S i)
include h

theorem pd : 0 < S.d i := S.positive_d i h.mem
theorem unit : ‖view S i‖ = 1 := Frame.dir_unit h.length
theorem rep : S.X i = ‖S.X i‖ • view S i := Frame.dir_eq h.length
theorem ap : 0 < aperture S i := div_pos h.pd h.length
theorem ma : 0 < mass S i := mul_pos h.pd h.ap
theorem spread : ‖S.X i‖ * aperture S i = S.d i := mul_div_cancel₀ _ h.length.ne'
theorem moment : ‖S.X i‖ * mass S i = S.d i ^ 2 := by
  rw [mass,mul_left_comm,h.spread,sq]

theorem dot (A : R3) : ‖S.X i‖ * inner ℝ A (view S i) = inner ℝ A (S.X i) := by
  rw [← real_inner_smul_right,← h.rep]

theorem station (x) : ‖S.X i‖ * aim S i x = |(S.L x).station (S.X i)| := by
  rw [aim,Site.station,← h.dot,abs_mul,abs_of_pos h.length]

theorem projection (hx : x ∈ i) : aim S i x ≤ 201*aperture S i := by
  apply le_of_mul_le_mul_left _ h.length
  rw [h.station,mul_left_comm, h.spread]
  exact ((S.L x).sizes _).2.trans (h.size x hx)

theorem power (hx : x ∈ i) (hy : ‖(S.L y).p‖ ≤ S.d i) :
    2*inner ℝ ((S.L y).p-(S.L x).p) (view S i) + ‖S.X i‖ * (aim S i y)^2 ≤
      50000 * mass S i := by
  have t : (S.L y).score (S.X i) ≤ (S.L x).score (S.X i) := (S.s.mark i h.mem).wins.win hx y
  unfold Site.score at t
  have a := ((S.L x).sizes (S.X i)).2.trans (h.size x hx)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  apply le_of_mul_le_mul_left _ h.length
  rw [mul_add,mul_left_comm,h.dot,inner_sub_left,← mul_assoc ‖S.X i‖ ‖S.X i‖,← sq,
    ← mul_pow,h.station,sq_abs,mul_left_comm, h.moment]
  linarith only [t,b,pow_le_pow_left₀ (norm_nonneg _) hy 2,sq_nonneg ‖(S.L x).p‖,
    sq_nonneg (S.d i)]

theorem gap (g : S.Hit i x y) (small : ‖S.Q i x‖ ≤ η/4*S.d i)
    (large : η*S.d i ≤ ‖S.Q i y‖) (off : ‖(S.L y).p‖ ≤ η/4*S.d i) :
    η^2/2 * mass S i ≤ 2*inner ℝ ((S.L x).p-(S.L y).p) (view S i) := by
  have t := g.tie
  unfold Site.score at t
  have pos := (norm_nonneg _).trans off
  have p := pow_le_pow_left₀ (norm_nonneg _) off 2
  have s := pow_le_pow_left₀ (abs_nonneg _) (((S.L x).sizes (S.X i)).2.trans small) 2
  rw [sq_abs] at s
  have n : ‖S.Q i y‖^2 = ‖(S.L y).p‖^2 + ((S.L y).station (S.X i))^2 :=
    (S.L y).station_norm _
  apply le_of_mul_le_mul_left _ h.length
  rw [mul_left_comm,h.moment,mul_left_comm _ (2:ℝ),h.dot,inner_sub_left]
  linarith only [t,p,s,n,pow_le_pow_left₀ (by linarith only [pos]) large 2,
    sq_nonneg ‖(S.L x).p‖,sq_nonneg (η*S.d i)]
end Pose

end
end Voronoi.Transverse
