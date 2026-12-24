import Voronoi.Slabs.Gaps

/-!
# What the short graph obtains at the start of the final suffix
-/

namespace Voronoi.Slabs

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
open Voyage
variable {name : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}

namespace Rows
variable (c : Rows s I b ε K₀ n m h name S₀)
include c

theorem gaps (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : stamp f .middle b i < stamp f .middle b j) :
    stamp f .middle b i + 10^40 * max (width f .middle i) (width f .middle j) ≤
      stamp f .middle b j ∧ Notches.gap m * normed f i < normed f j :=
  let v := c.chosen.increasing c.toFamily mi mj a l
  ⟨c.toFamily.gap mi mj a v,c.sparse mi mj v⟩

theorem held (mi : i ∈ I) {x y : I}
    (a : f.R.short i = f.R.short x.val) (w : name i = name x.val)
    (l : stamp f .middle b i < stamp f .middle b x.val)
    (z : Room (rows s I .middle b name) e x y) :
    Held f e i y.val (orient ε e) (basic f i) (Strong f b e (c.mem mi) (f.sigma i) 1) := by
  have v := c.chosen.increasing c.toFamily mi x.property a l
  have k : basic f i ≤ (s.coarse x.val).radius := by
    linarith only [c.scale mi x.property a w,c.size.cost _ mi,c.size.small _ x.property,
      c.positive x.property,s.scale (c.mem x.property)]
  exact Voyage.middle c.toClock mi (Dial.common a e) c.near
    (Scalar.short.mpr ⟨a,w⟩) k l.le (fun q => ⟨q,c.strong mi x.property a v⟩) z

end Rows

end
end Voronoi.Slabs
