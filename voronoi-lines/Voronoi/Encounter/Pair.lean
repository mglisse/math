import Voronoi.Encounter.Bound

/-!
# A return to the first band near the initial station
-/

namespace Voronoi.Encounter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
open Voyage

theorem calm (mi : i ∈ S.M) (mj : j ∈ S.M) (r : f.R.long e i = f.R.long e j)
    (u : 10^10 * delta f e i j ≤ theta f i + theta f j) : Beam.Pair f e i j := by
  refine ⟨mi,mj,r,?_⟩
  have x := mul_le_mul_of_nonneg_left u (mul_pos (S.positive_r _ mi) (S.positive_r _ mj)).le
  have l : S.r i * theta f i = f.t i := mul_div_cancel₀ _ (S.positive_r _ mi).ne'
  have k : S.r j * theta f j = f.t j := mul_div_cancel₀ _ (S.positive_r _ mj).ne'
  linarith only [x,congrArg (S.r j * ·) l,congrArg (S.r i * ·) k]

structure Return (s : Scene f) (e : Bool) (i j k : Finset S.label) : Prop where
  calm : Beam.Pair f e i j
  cell : s.coarse i = s.coarse j
  last : k ∈ S.M
  band : Guard.band S i = Guard.band S k
  role : f.R.atEnd e i = f.R.atEnd e k
  near : 10000 * dist (point f e k) (point f e i) ≤ S.d i

namespace Return
variable (a : Return s e i j k)
include a

theorem next : f.R.atEnd e j = f.R.atEnd e k := a.calm.left.symm.trans a.role

theorem first : S.d i + dist (point f e j) (point f e i) ≤ S.r j * width f .middle i := by
  have l := capacity a.calm a.cell a.calm.later rfl
  have w := s.scale a.calm.later
  rw [←a.cell] at w
  linarith only [l,a.calm.station.1,s.scale a.calm.mem,w,(s.coarse i).pos]

theorem second : S.d j + dist (point f e k) (point f e j) ≤ S.r k * width f .middle j := by
  have l := capacity a.calm.symm a.cell.symm a.last a.band
  have w := s.scale a.calm.mem
  rw [a.cell] at w
  linarith only [l,a.calm.station.1,s.scale a.calm.later,w,(s.coarse j).pos,a.near,
    dist_triangle_right (point f e k) (point f e j) (point f e i)]

end Return

end
end Voronoi.Encounter
