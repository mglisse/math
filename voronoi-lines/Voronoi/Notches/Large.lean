import Voronoi.Notches.Pair

/-!
# Reading the order of the lengths along a fixed short pair
-/

namespace Voronoi.Notches

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}

theorem match_site (a : f.R.short i = f.R.short j) (e) : site f e i = site f e j :=
  congrArg S.L (Dial.common a e)

theorem change (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (e) : |reading f e j - reading f e i| ≤ delta f e i j * f.sigma i := by
  have t := Steering.delta (ball f e mi) (Pointer.later f e mj (Dial.common a e))
    (site f (!e) i)
  rw [partner,later_pole,later_turn] at t
  rw [Pointer.reading,←match_site a]
  exact t

theorem growth (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (g : Bend.Big f j) (e) : normed f j ≤ 2*(normed f i + delta f e i j) := by
  have t := (abs_sub_abs_le_abs_sub _ _).trans (change mi mj a e)
  apply le_of_mul_le_mul_left _ (f.ps mi)
  have l := Pointer.lower mj g e
  have u := Pointer.upper f mi e
  rw [←Pointer.mul f mj,←Mast.sigma a] at l
  rw [←Pointer.mul f mi] at u
  linarith only [l,u,t]

theorem ordered (c : Clock s I .middle b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : stamp f .middle b i ≤ stamp f .middle b j) :
    normed f i ≤ 8*normed f j := by
  have t := middle_dir c.aim c.mem mi (c.mem mj) (Dial.common a false) (c.here _ mi)
    (c.window mi) (c.window mj) l
  rw [Steering.Directed,Steering.value,Pointer.ratio,later_pole,later_turn,match_site a (!false)] at t
  have v : Pointer.angle f i ≤ 8*(orient ε false * reading f false j) := (le_max_left ..).trans t
  have w := (Steering.signed_le (Pointer.unit c.aim.sign false) _).trans
    (Pointer.upper f (c.mem mj) false)
  apply le_of_mul_le_mul_left _ (f.ps (c.mem mi))
  rw [←Pointer.mul f (c.mem mi)] at v
  rw [←Pointer.mul f (c.mem mj),←Mast.sigma a] at w
  linarith only [v,w]

end
end Voronoi.Notches
