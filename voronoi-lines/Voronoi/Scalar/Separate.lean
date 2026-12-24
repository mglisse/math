import Voronoi.Scalar.Paint

/-!
# Close times on a long row force a common band
-/

namespace Voronoi.Scalar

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

namespace Clock
variable (c : Clock s I zone b ε K₀ n)
include c

theorem window (mi : i ∈ I) : Placed f zone b i (stamp f zone b i) :=
  placed f c.scalar b (c.mem mi)

theorem close_time (mi : i ∈ I) (mj : j ∈ I) (h : f.R.atEnd e i = f.R.atEnd e j)
    (w : |stamp f zone b i - stamp f zone b j| ≤ 10^40 * max (width f zone i) (width f zone j)) :
    delta f e i j ≤ 10^50 * max (width f zone i) (width f zone j) := by
  let M := max (width f zone i) (width f zone j)
  change |stamp f zone b i - stamp f zone b j| ≤ 10^40 * M at w
  have l : width f zone i ≤ M := le_max_left ..
  have r : width f zone j ≤ M := le_max_right ..
  have x := c.window mi e
  have y := c.window mj e
  have q : |step f e b i j| ≤ 10^41 * M := by
    unfold step
    apply abs_le.mpr
    constructor <;> linarith only [x.1,x.2,y.1,y.2,l,r,width_pos f (c.mem mi) zone,
      width_pos f (c.mem mj) zone,(abs_le.mp w).1,(abs_le.mp w).2]
  change delta f e i j ≤ 10^50 * M
  linarith only [q,l,width_pos f (c.mem mi) zone,arc (c.mem mi) (c.mem mj) h c.aim.caps]

theorem similar (mi : i ∈ I) (mj : j ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (w : |stamp f zone b i - stamp f zone b j| ≤ 10^40 * max (width f zone i) (width f zone j)) :
    Similar f zone i j :=
  close c.toData c.scalar c.agree mi mj r v (c.close_time mi mj (congrArg Prod.fst r) w)

end Clock

end
end Voronoi.Scalar
