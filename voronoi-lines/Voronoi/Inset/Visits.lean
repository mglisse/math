import Voronoi.Inset.Test

/-!
# The fine node comes before the next coarse node of a name
-/

namespace Voronoi.Inset

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
open Glint
variable {c₀ : Compass.Settings p}
variable {κ : Type} {key : Finset S.label → κ}

namespace Names
variable (a : Names s I key)
include a

theorem gap (mi : i ∈ I) (mj : j ∈ I) (u : f.R.short i = f.R.short j)
    (b : key i = key j) (d : i ≠ j) (r : S.r i ≤ S.r j) :
    10^16*S.r i < S.r j ∧ 10^16*f.t i < (s.fine j).radius :=
  pressure (a.mem mi) (a.mem mj) (a.shade _ mi _ mj) u
    (a.spread mi mj (Prod.ext u b) d) r (a.close mi mj b)

theorem after (mi : i ∈ I) (mj : j ∈ I) (u : f.R.short i = f.R.short j)
    (b : key i = key j) (d : i ≠ j) (r : S.r i ≤ S.r j) :
    s.fine j < s.coarse i :=
  follows (a.mem mi) (a.mem mj) (a.shade _ mi _ mj) u
    (a.spread mi mj (Prod.ext u b) d) r (a.close mi mj b)
      ((a.share mj mi b.symm).trans (s.chain (a.mem mi)).1)

theorem between (o : Branches.Traversal w) :
    Between I (w ∘ s.coarse) (w ∘ s.fine) f.R.short key := by
  refine ⟨fun _ m => o.mono (path s (a.mem m)),?_⟩
  intro i mi j mj u b p
  have d : i ≠ j := fun y => p.ne (congrArg (w ∘ s.coarse) y)
  rcases le_total (S.r j) (S.r i) with r|r
  · exact o.mono (a.after mj mi u.symm b.symm d.symm r).le
  exact (p.not_ge (o.mono ((path s (a.mem mj)).trans (a.after mi mj u b d r).le))).elim

end Names

end
end Voronoi.Inset
