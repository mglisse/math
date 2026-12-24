import Voronoi.Voyage.Small

/-!
# Propagation at a small reading with the original keys
-/

namespace Voronoi.Voyage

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
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

open Scalar

theorem reach (c : Clock s I .low b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.atEnd e i = f.R.atEnd e j)
    (l : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b j) :
    Pointer.Test f e (c.mem mi) j (f.sigma i) (orient ε e) False (S.r j * delta f e i j) := by
  obtain ⟨x,y⟩ := low_room (c.mem mi) (c.mem mj) a (c.window mi) (c.window mj) l
  have q : 8 * normed f i ≤ delta f e i j := by
    linarith only [y,room_low (c.mem mi) (c.here _ mi),width_pos f (c.mem mi) .low,
      width_pos f (c.mem mj) .low]
  simpa only [one_mul] using Pointer.low c.aim (c.mem mi) (c.mem mj) mi a
    (by norm_num : |(1:ℝ)| = 1) (by rwa [one_mul]) q

theorem small (c : Clock s I .low b ε K₀ n) (mi : i ∈ I)
    (a : f.R.long e i = f.R.long e x₀.val) (v : s.coarse i = s.coarse x₀.val)
    (l : stamp f .low b i < stamp f .low b x₀.val)
    (u : Room (rows s I .low b (Guard.band S)) e x₀ y₀) :
    Held f e i y₀.val (orient ε e) (basic f i) False := by
  have z : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b x₀.val := by
    linarith only [c.gap mi x₀.property a v l,le_max_left (width f .low i) (width f .low x₀.val),
      width_pos f (c.mem mi) .low]
  have h : f.R.atEnd e i = f.R.atEnd e x₀.val := congrArg Prod.fst a
  exact follow (K:=f.sigma i) (d₀:=fun k => S.r k * delta f e i k) c.mem (c.mem mi) u
    (fun _ _ => paid c mi z)
    (fun j r => reach c mi j.property (h.trans (Room.common r)) (later_low z r))
    (start c mi x₀.property v e (self c mi x₀.property z e))

end
end Voronoi.Voyage
