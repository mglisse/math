import Voronoi.Encounter.Fixed

/-!
# A key cannot reappear in the wrong angular subtree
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

theorem exit (c : Batch.Data f I .stable n) (x : Setting f I .stable b ε)
    (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (q : f.R.short i = f.R.short k) (z : Guard.band S i = Guard.band S k)
    (w : 10^14 * delta f false i k ≤ theta f i)
    (l : 10^80 * theta f j ≤ theta f i) (u : theta f k ≤ 10^3 * theta f j)
    (y : delta f false j k ≤ 10^58 * theta f j) : False := by
  have t := tp f (c.mem mi)
  have p := tp f (c.mem mj)
  have r₀ := Notches.stable c mi mk q (by linarith only [w,t])
  have b₀ : delta f e j k ≤ 10^60 * theta f j := by
    linarith only [switch f (c.mem mj) (c.mem mk) e,y,u,p]
  have g : 10^10 * delta f e i j ≤ theta f i := by
    linarith only [triangle f e i j k,switch f (c.mem mi) (c.mem mk) e,b₀,u,l,w,t,p]
  have f₀ := stable c x mi mj mk r v z (Dial.common q e)
    (r₀.near (Dial.same (c.mem mk) (c.mem mi) z.symm) e) g b₀
  linarith only [p,l,f₀.2]

end
end Voronoi.Encounter
