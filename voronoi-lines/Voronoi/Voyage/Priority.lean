import Voronoi.Voyage.Middle

/-!
# A signed bound at every mark reached by a middle-range suffix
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

theorem init (mi : i ∈ S.M) (mj : j ∈ S.M)
    (u : Link s.net f.pos (point f e) i j (s.coarse j).radius)
    (v : B ≤ (s.coarse j).radius) (r : 10^21 * (s.coarse j).radius ≤ D) :
    B + dist (point f e j) (point f e i) ≤ D := by
  linarith only [v,r,u.symm.near (s.member mj) (s.member mi),(s.coarse j).pos]

theorem middle (c : Clock s I .middle b ε K₀ n) (mi : i ∈ I)
    (a : f.R.atEnd e i = f.R.atEnd e x₀.val)
    (y : Near (rows s I .middle b q))
    {o : Option Bool} (z : (rows s I .middle b q).name o i = (rows s I .middle b q).name o x₀.val)
    (cost : basic f i ≤ (s.coarse x₀.val).radius)
    (l : stamp f .middle b i ≤ stamp f .middle b x₀.val)
    (v : hard → Pointer.Strong f b e (c.mem mi) (f.sigma i) 1 ∧
      stamp f .middle b i + normed f i ≤ stamp f .middle b x₀.val)
    (u : Room (rows s I .middle b q) e x₀ y₀) :
    Held f e i y₀.val (orient ε e) (basic f i) hard := by
  refine follow (K:=f.sigma i) (d₀:=distance f e i) c.mem (c.mem mi) u ?_ ?_ ?_
  · intro j k _ h r
    exact y.paid c.mem r (middle_capacity c mi k.property (a.trans (Room.common h)) (later l h))
  · intro k h
    apply middle_test c mi k.property (a.trans (Room.common h)) (later l h)
    intro w
    exact ⟨(v w).1,(v w).2.trans ((ordered x₀.property k.property).mp (Room.later h))⟩
  exact init (c.mem mi) (c.mem x₀.property) (y.link c.mem mi x₀.property z e)
    cost (middle_capacity c mi x₀.property a l)

end
end Voronoi.Voyage
