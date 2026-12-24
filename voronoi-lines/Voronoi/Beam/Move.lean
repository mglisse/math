import Voronoi.Beam.Midpoint

/-!
# Distances moved by the two contacts of a long pair
-/

namespace Voronoi.Beam

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Midpoints (motion)

/-- The sum of the two displacement vectors is small. If one
diameter dominates, neither displacement can be small. -/
theorem sum (a : 1000*‖X+U-(Y+Z)‖ ≤ A+B)
    (l : ‖Z-Y‖ ≤ A) (u : ‖U-X‖ ≤ B) (v : B ≤ 2*‖U-X‖) :
    dist X Y ≤ A+B ∧ B ≤ 3*A+5*dist X Y := by
  let M := X+U-(Y+Z)
  have f : ‖M+(Z-Y)‖ ≤ ‖M‖+‖Z-Y‖ := norm_add_le ..
  have g : ‖M+(Z-Y)-(U-X)‖ ≤ ‖M+(Z-Y)‖+‖U-X‖ := norm_sub_le ..
  have z : M+(Z-Y)-(U-X) = (2:ℝ) • (X-Y) := by
    unfold M
    rw [two_smul]
    abel
  have t := norm_sub_le (M+(Z-Y)) ((2:ℝ) • (X-Y))
  rw [←z,sub_sub_cancel] at t
  rw [z,norm_smul,Real.norm_of_nonneg (by norm_num)] at g t
  change 1000*‖M‖ ≤ A+B at a
  rw [dist_eq_norm]
  constructor <;> linarith only [a,g,t,f,l,u,v,norm_nonneg (Z-Y),norm_nonneg (U-X),
    norm_nonneg (X-Y)]

theorem move (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x) (h : z = x ∨ z = y) :
    dist (S.Q j z) (S.Q i z) ≤ S.d i+S.d j ∧
    S.d j ≤ 3*S.d i + 5*dist (S.Q j z) (S.Q i z) := by
  have l := midpoint b d a
  rcases h with rfl|rfl
  · exact sum l (upper f b) (upper f d) d.span
  unfold Midpoints.motion at l
  rw [add_comm (S.Q i x),add_comm (S.Q j x)] at l
  exact sum l (upper f (Climb.reverse b)) (upper f (Climb.reverse d)) (Climb.reverse d).span

theorem same_band (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x)
    (k : Guard.band S i = Guard.band S j) : S.d i ≤ 20*S.d j := by
  have h := same b.hit.mem d.hit.mem k
  apply le_of_mul_le_mul_left _ (S.positive_r _ d.hit.mem)
  linarith only [ratio b d a,mul_le_mul_of_nonneg_right h (S.positive_d _ d.hit.mem).le]

theorem separated (b : Long f i x y) (d : Long f j x y) (a : Calm f i j x)
    (k : Guard.band S i < Guard.band S j) : 10^14*S.d i ≤ S.d j := by
  have h := Dial.band f b.hit.mem d.hit.mem k
  apply le_of_mul_le_mul_left _ (S.positive_r _ b.hit.mem)
  linarith only [ratio b d a,mul_le_mul_of_nonneg_right h (S.positive_d _ b.hit.mem).le,
    mul_pos (S.positive_r _ b.hit.mem) (S.positive_d _ d.hit.mem)]

end
end Voronoi.Beam
