import Voronoi.Pointer.Direction

/-!
# Signs at the two ends of the short chord
-/

namespace Voronoi.Pointer

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def orient (ε : ℝ) (e : Bool) := if e then -ε else ε

theorem unit (h : |ε| = 1) (e : Bool) : |orient ε e| = 1 := by
  cases e <;> simp [orient,h]

theorem back (f : Model S p) (e) (i) : vector f (!e) i = -vector f e i := by
  rw [vector,Bool.not_not,vector,neg_sub]

theorem sign_change (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    |reading f e i + reading f (!e) i| ≤ angle f i*f.sigma i := by
  have t := abs_real_inner_le_norm (pole f e i-pole f (!e) i) (vector f e i)
  rw [norm_vector,other f mi,inner_sub_left,read_vector] at t
  rwa [←read_vector f (!e),back,inner_neg_right,← sub_eq_add_neg]

theorem pairing (mi : i ∈ S.M) (h : Bend.Big f i)
    (z : |ε| = 1) (w : 0 ≤ ε * reading f false i) (e : Bool) :
    angle f i ≤ 2*(orient ε e * reading f e i) := by
  have a : |reading f false i| = ε * reading f false i := by
    rw [←abs_of_nonneg w,abs_mul,z,one_mul]
  have r := lower mi h e
  cases e
  · rw [a] at r
    exact r
  rcases Steering.multiply z (reading f true i) with b|b
  · have l := (Steering.signed_le z _).trans (sign_change f mi false)
    have g := mul_le_mul_of_nonneg_left (f.tiny_angle mi) (ap f mi).le
    change ε*(reading f false i + reading f true i) ≤ _ at l
    exact False.elim (by linarith only [lower mi h false,r,g,a,l,b,ap f mi])
  change angle f i ≤ 2*((-ε)*reading f true i)
  linarith only [b,r]

end
end Voronoi.Pointer
