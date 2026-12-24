import Voronoi.Glint.Levels

/-!
# Moving the position estimates to leaves of the existing tree
-/

namespace Voronoi.Glint

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {name : Finset S.label → ℕ}
open Pointer Beacon

theorem link (s : Scene f) (mi : i ∈ S.M) (mk : k ∈ S.M)
    (a : dist (f.pos k) (f.pos i) ≤ 3*S.d i) : s.coarse i ≤ s.leaf k := by
  have t : dist (f.pos k) (f.pos i) ≤ Ticks.pow16 (s.W i)/8 := by
    rw [←s.basic mi]
    linarith only [a,room s mi,S.positive_d _ mi]
  exact (s.cells.padded _ mi _ (s.member mk) t).le.trans (s.net.contains ..)

theorem one (mi : i ∈ S.M) (mj : j ∈ S.M)
    (c : color s e i = color s e j) (b : f.R.long e i = f.R.long e j)
    (u : dist (f.pos k) (f.pos i) ≤ 3*S.d i) (v : dist (f.pos k) (f.pos j) ≤ 3*S.d j)
    (a : Apart f i j) : False := by
  linarith only [distant mi mj c b a,u,v,dist_triangle_left (f.pos i) (f.pos j) (f.pos k),
    le_max_left (S.d i) (S.d j),le_max_right (S.d i) (S.d j),S.positive_d _ mi]

theorem child {m₀ : Finset S.label} (mi : i ∈ S.M) (mj : j ∈ S.M)
    (mk : k ∈ S.M) (ml : l ∈ S.M) (m : m₀ ∈ S.M)
    (c : color s e i = color s e j) (b : f.R.long e i = f.R.long e j)
    (u : dist (f.pos k) (f.pos i) ≤ 3*S.d i) (v : dist (f.pos l) (f.pos j) ≤ 3*S.d j)
    (z : f.R.long e i = f.R.long e m₀) (h : s.coarse i < s.coarse m₀)
    (x : s.coarse m₀ ≤ s.leaf k) (y : s.coarse m₀ ≤ s.leaf l)
    (a : Apart f i j) : False := by
  linarith only [distant mi mj c b a,u,v,nested mi m z h,s.within mk ml x y,
    dist_triangle_left (f.pos i) (f.pos j) (f.pos k),
    dist_triangle (f.pos k) (f.pos l) (f.pos j),
    le_max_left (S.d i) (S.d j),le_max_right (S.d i) (S.d j),S.positive_d _ mi]

end
end Voronoi.Glint
