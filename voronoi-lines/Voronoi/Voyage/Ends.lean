import Voronoi.Voyage.Coarse

/-!
# Starting in the same row and using all later observations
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
variable {q : Finset S.label → β₁}

theorem later (l : stamp f zone b i ≤ stamp f zone b x₀.val)
    (u : Room (rows s I zone b q) e x₀ y₀) :
    stamp f zone b i ≤ stamp f zone b y₀.val :=
  l.trans ((ordered x₀.property y₀.property).mp (Room.later u))

theorem later_low (l : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b x₀.val)
    (u : Room (rows s I .low b q) e x₀ y₀) :
    stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b y₀.val :=
  l.trans ((ordered x₀.property y₀.property).mp (Room.later u))

theorem cheap (c : Clock s I zone b ε K₀ n) (mi : i ∈ I) :
    10^100*basic f i ≤ S.d i := by
  apply scalar_cost (c.mem mi) (c.thin _ mi)
  have a := c.here _ mi
  have t := c.scalar
  cases zone
  · exact (low (c.mem mi) a).trans
      (le_mul_of_one_le_left (f.pt (c.mem mi)).le (by norm_num [Batch.cutoff]))
  · exact a.2
  contradiction

theorem enough (mi : i ∈ S.M) (mj : j ∈ S.M) (z : s.coarse i = s.coarse j)
    (e) (u : B ≤ S.d i) (w : 10^21 * (s.coarse j).radius ≤ D) :
    B + dist (point f e j) (point f e i) ≤ D := by
  have t := (coarse mi mj z e).symm.near (s.member mj) (s.member mi)
  have v := s.scale mi
  rw [z] at v
  linarith only [t,u,v,w,(s.coarse j).pos]

theorem start (c : Clock s I zone b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (z : s.coarse i = s.coarse j) (e) (w : 10^21 * (s.coarse j).radius ≤ D) :
    basic f i + dist (point f e j) (point f e i) ≤ D :=
  enough (c.mem mi) (c.mem mj) z e
    (by linarith only [cheap c mi,S.positive_d _ (c.mem mi)]) w

end
end Voronoi.Voyage
