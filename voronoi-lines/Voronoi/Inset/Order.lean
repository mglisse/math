import Voronoi.Inset.Overlap

/-!
# Pricing the test at twice the number of steps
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

def Paid (p : Plot.Parameters χ) (h n : ℕ) :=
  ∃ c : Compass.Settings p, Depot.Allowed h n (2*c.length) (c.cost h)

theorem paid (p : Plot.Parameters χ) (b : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Paid p) (Agreement.Bound depth₀) := by
  obtain ⟨c,hc⟩ := Compass.settings_at p b
  have v := Once.expense (2*c.length) (u:=c.cost) (OneBand.density hc)
  exact ⟨_,v,fun _ _ l => ⟨c,Depot.allowed (by have := c.many; omega) l⟩⟩

namespace Names
variable (a : Names s I key)
include a

theorem count (z : Paid p h m) (t : levels S.n = h) (o : Branches.Traversal w)
    (r : Needle.Prices S f.t f.R m) (y : RunsOf I (w ∘ s.fine) f.R.short key)
    (b : units I f.R.short key ≤ K₀) (c : ∀ e, units I (f.R.long e) s.coarse ≤ K₀) :
    I.card ≤ K₀ * Fine.shortCost m := by
  subst h
  obtain ⟨g,u⟩ := z
  have v := a.between o
  exact Fine.short (f.roles.valid.sub a.mem) ((card_le_card a.mem).trans (Needle.size S))
    u b (fun e => (Fine.map_record ..).trans (c e))
    (v.unique (y.unique ((by decide : 2 ≤ 3).trans g.many))) (v.recurs (a.recurring g o))
    (Fine.transform ((s.localTravel r).1.sub a.mem) o)

end Names

end
end Voronoi.Inset
