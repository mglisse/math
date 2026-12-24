import Voronoi.Slabs.Split

/-!
# A short row controls both contacts at its own scale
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

theorem motion (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) (e) :
    dist (point f e j) (point f e i) ≤ 3*(basic f j+basic f i) := by
  linarith only [movement f e j i,travel mi mj a,Pointer.room f mi,Pointer.room f mj]

namespace Rows
variable (c : Rows s I b ε K₀ n m h name S₀)
include c

theorem positive (mi : i ∈ I) : 0 < S₀ i :=
  (Pointer.positive f (c.mem mi)).trans_le (c.size.cost _ mi)

theorem length (mi : i ∈ I) : f.len i ≤ S₀ i :=
  (Pointer.room f (c.mem mi)).trans (c.size.cost _ mi)

theorem scale (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (x : name i = name j) : S₀ i = S₀ j :=
  c.size.fixed mi mj (Prod.ext a x)

theorem station (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (x : name i = name j) (e) : dist (point f e j) (point f e i) ≤ 6*S₀ i := by
  linarith only [motion (c.mem mi) (c.mem mj) a e,c.scale mi mj a x,
    c.size.cost _ mi,c.size.cost _ mj]

theorem near : Voyage.Near (rows s I .middle b name) := by
  intro i mi j mj l e
  obtain ⟨a,x⟩ := Scalar.short.mp l
  linarith only [c.station mj mi a.symm x.symm e,c.size.small _ mj,c.positive mj]

end Rows

end
end Voronoi.Slabs
