import Voronoi.Encounter.Cost

/-!
# A common displacement limit for the uses of a fine record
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

def limit (S : Sample R3 χ) (i : Finset S.label) := S.d i/10^10

theorem travel (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) :
    dist (f.pos j) (f.pos i) ≤ 2*(basic f j+basic f i) := by
  have v := Mast.travel mi mj a
  change _ ≤ 2 * (Mast.offset f j + Mast.offset f i) at v
  change _ ≤ 2 * (f.len j+Mast.offset f j + (f.len i+Mast.offset f i))
  linarith only [v,f.pl mi,f.pl mj]

theorem contact (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (u : 10^100*basic f i ≤ S.d i) (h : s.fine i ≤ s.bottom j) :
    basic f j ≤ limit S i := by
  have v : dist (f.pos i) (f.pos j) ≤ 4*(s.fine i).radius :=
    s.within mi mj (s.contains ..) (h.trans (s.chain mj).1)
  have x := Mast.change mi mj a
  change f.len j + Mast.offset f j ≤ S.d i / 10^10
  change 10^100 * (f.len i+Mast.offset f i) ≤ S.d i at u
  linarith only [x,v,Dial.above s mj h,(s.low mi).1,u,f.pl mi,S.positive_d _ mi]

end
end Voronoi.Slabs
