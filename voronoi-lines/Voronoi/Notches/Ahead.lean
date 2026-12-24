import Voronoi.Notches.Rank

/-!
# A time gap on the whole physical short pair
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

namespace Family
variable (c : Family s I b ε K₀ n m)
include c

theorem ahead (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : tick f i < tick f j) :
    stamp f .middle b i + normed f j/10 ≤ stamp f .middle b j := by
  have x := Scalar.arc (c.mem mi) (c.mem mj) (Dial.common a false) c.aim.caps
  have y := c.turns mi mj a l false
  have t := c.distinct mi mj a l
  obtain ⟨z,u⟩ := c.window mi false
  obtain ⟨v,w⟩ := c.window mj false
  rcases le_total 0 (Pointer.step f false b i j) with g|g
  · rw [abs_of_nonneg g] at x
    unfold Pointer.step at x
    linarith only [x,y,z,w,room_mid (c.mem mj) (c.here _ mj),
      width_pos f (c.mem mi) .middle,width_pos f (c.mem mj) .middle]
  rw [abs_of_nonpos g] at x
  unfold Pointer.step at x
  linarith only [x,y,t,u,v,room_mid (c.mem mi) (c.here _ mi),c.wide mi mj l,
      width_pos f (c.mem mi) .middle,width_pos f (c.mem mj) .middle]

theorem strong (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : tick f i < tick f j) :
    stamp f .middle b i + normed f i ≤ stamp f .middle b j := by
  linarith only [c.ahead mi mj a l,c.wide mi mj l,np f (c.mem mi)]

theorem gap (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : tick f i < tick f j) :
    stamp f .middle b i + 10^40 * max (width f .middle i) (width f .middle j) ≤
      stamp f .middle b j := by
  rcases max_choice (width f .middle i) (width f .middle j) with v|v <;> rw [v] <;>
    linarith only [c.ahead mi mj a l,c.wide mi mj l,room_mid (c.mem mi) (c.here _ mi),
      room_mid (c.mem mj) (c.here _ mj),width_pos f (c.mem mi) .middle,width_pos f (c.mem mj) .middle]

end Family

end
end Voronoi.Notches
