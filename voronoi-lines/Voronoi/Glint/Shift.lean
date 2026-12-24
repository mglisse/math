import Voronoi.Glint.Ray

/-!
# A large turn at either short end
-/

namespace Voronoi.Glint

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
open Pointer Beacon

def Apart (f : Model S p) (i j : Finset S.label) :=
  10^30 * max (theta f i) (theta f j) ≤ delta f false i j

theorem swap (u : Apart f i j) : Apart f j i := by
  rwa [Apart,max_comm,Dial.flip]

theorem change (f : Model S p) (m : i ∈ S.M) (e : Bool) :
    dist (pole f e i) (pole f false i) ≤ theta f i := by
  have v := Scalar.exchange f (by decide : Zone.low ≠ .stable) m e
  have z := (dist_nonneg (x:=pole f e i) (y:=pole f false i)).trans v
  exact v.trans ((le_mul_of_one_le_left z (one_le_pow₀ (by norm_num))).trans
    (Scalar.contract f (by decide : Zone.low ≠ .stable) m))

theorem far (mi : i ∈ S.M) (mj : j ∈ S.M) (a : Apart f i j) (e : Bool) :
    10^26*theta f i ≤ ‖pole f e j-pole f e i‖ := by
  have g : 10^30 * theta f i ≤ dist (pole f false i) (pole f false j) := by
    rw [dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)).trans a
  have b : 10^30 * theta f j ≤ dist (pole f false i) (pole f false j) := by
    rw [dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)).trans a
  rw [← dist_eq_norm,dist_comm]
  linarith only [g,b,tp f mi,change f mi e,change f mj e,
    dist_triangle_left (pole f false i) (pole f false j) (pole f e i),
    dist_triangle (pole f e i) (pole f e j) (pole f false j)]

end
end Voronoi.Glint
