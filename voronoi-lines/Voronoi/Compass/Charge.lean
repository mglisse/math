import Voronoi.Compass.Select

/-!
# One uniform price for paths and for requests below paid starts
-/

namespace Voronoi.Compass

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
open Duo
variable {q₀ t₀ r₂ : Finset S.label → s.Cell}
variable {step : Finset S.label → Finset S.label → Prop}
variable {h : ℕ}
variable {c₀ : Settings p}

def Paid (p : Plot.Parameters χ) (F h n : ℕ) :=
  ∃ c : Settings p, Depot.Allowed h n c.length (c.cost h) ∧ Lanes.toll c.length h F ≤ n

theorem paid (p : Plot.Parameters χ) (F : ℕ)
    (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Paid p F) (Agreement.Bound depth₀) := by
  obtain ⟨c,hc⟩ := settings_at p pz
  have v := (Once.expense c.length (u:=c.cost) (OneBand.density hc)).add (Once.lanes _ c.length F)
  refine ⟨_,v,fun _ _ b => ⟨c,Depot.allowed ((by decide : 2 ≤ 3).trans c.many)
    ((Nat.le_add_right ..).trans b),(Nat.le_add_left ..).trans b⟩⟩

theorem path (z : Paid p F h n) (eq : levels S.n = h) (o : Branches.Walks w w')
    (test : Test (s:=s) I q₀ (fun i j => q₀ j < t₀ i)) :
    Depot.PathTest I t₀ q₀ s.bottom f.R.short w w' h F n := by
  subst h
  obtain ⟨c,d,l⟩ := z
  have v {w : s.Cell → ℕ} (a : Branches.Traversal w) :
      Lanes.Repeated I t₀ q₀ s.bottom f.R.short w c.length (c.cost (levels S.n)) := by
    intro E A mem edge together sorted skip
    exact select c a test mem edge together sorted (fun i j t => skip j i t)
  exact ⟨c.length,_,d.1,l,d.2.2,v o.left,v o.right⟩

theorem starts (z : Paid p F h n) (eq : levels S.n = h) (o : Branches.Traversal w)
    (test : Test (s:=s) I q₀ (fun i j => q₀ i ≤ t₀ j))
    (h₀ : ∀ i ∈ I, r₂ i ≤ t₀ i ∧ t₀ i ≤ s.bottom i) :
    ∃ b D, Depot.Allowed h n b D ∧ Depot.Repeated I q₀ r₂ f.R.short w b D := by
  subst h
  obtain ⟨c,d,_⟩ := z
  refine ⟨_,_,d,?_⟩
  intro E A mem edge together sorted
  have g (i j a) := (together i j a).trans (h₀ _ (mem j a)).1
  exact select c o test mem edge (fun i j a => (g i j a).trans (h₀ _ (mem j a)).2)
    sorted (fun i j _ => g i j)

end
end Voronoi.Compass
