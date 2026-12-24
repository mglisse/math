import Voronoi.Encounter.Scale

/-!
# The error in changing roles is negligible at the accuracy scale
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

theorem precision (f : Model S p) (mi : i ∈ S.M) (e) :
    10^100*dist (pole f e i) (pole f false i) ≤ theta f i := by
  linarith only [exchange f (by decide : Zone.middle ≠ .stable) mi e,
    contract f (by decide : Zone.middle ≠ .stable) mi]

theorem switch (f : Model S p) (mi : i ∈ S.M) (mj : j ∈ S.M) (e) :
    10^100 * delta f e i j ≤ 10^100 * delta f false i j + theta f i + theta f j := by
  have t := dist_triangle (pole f e i) (pole f false i) (pole f e j)
  have w := dist_triangle_right (pole f false i) (pole f e j) (pole f false j)
  rw [delta,delta,←dist_eq_norm,←dist_eq_norm]
  linarith only [t,w,precision f mi e,precision f mj e]

theorem triangle (f : Model S p) (e) (i j k) :
    delta f e i j ≤ delta f e i k + delta f e j k := by
  simpa only [delta,dist_eq_norm] using dist_triangle_right (pole f e i) (pole f e j) (pole f e k)

theorem aligned (c : Batch.Data f I .stable n) (x : Setting f I .stable b ε)
    (mi : i ∈ I) (mj : j ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (l : 10^12 * delta f false i j ≤ theta f i)
    (y : theta f j ≤ 10^3*theta f i) (u : theta f i ≤ 10^3*theta f j) :
    Guard.band S i = Guard.band S j := by
  have t := switch f (c.mem mi) (c.mem mj) e
  apply (fixed c x mi mj r v ?_ ?_).1 <;> linarith only [l,y,u,t,tp f (c.mem mi)]

end
end Voronoi.Encounter
