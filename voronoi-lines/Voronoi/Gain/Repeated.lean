import Voronoi.Strips.Reverse
import Voronoi.Gain.Words

/-!
# Graph bound at the larger cells in the absence of returns
-/

namespace Voronoi.Gain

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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}

theorem covered (s : Scene f) (b : Names f I name)
    (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j) (h : name i = name j) (e : Bool) :
    dist (s.far i).center (point f e j) ≤ 100*(s.far i).radius := by
  have v := Dial.inside s (b.sub mi) ((s.chain (b.sub mi)).2.2.2.2.2.1.trans
    (Dial.branch s (b.sub mi))) e
  linarith only [v,b.near mi mj a h e,(s.travel (b.sub mi)).1,(s.far i).pos,
    dist_triangle_right (s.far i).center (point f e j) (point f e i)]

def count (c₀ : Settings p) := Strips.steps c₀.D (rows c₀)+3

theorem repeated (c₀ : Settings p) (o : Branches.Traversal w) (b : Names f I name)
    (u : Shelter.Clean f) (free : Revisits.Free I (Again f name)) :
    Recurs I (w ∘ s.far) f.R.short name (count c₀) (charge c₀ (levels S.n)) := by
  intro E A mem edge same sort
  rcases E.eq_empty_or_nonempty with z|v
  · exact Horizon.empty z _
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr v
  have cov : Horizon.Covered s.far (Compass.contact f) A :=
    fun i j a => covered s b (mem i a) (mem j a) ((edge _ _).trans (edge _ _).symm) (same i j a)
  have size : Strips.steps c₀.D (rows c₀) ≤ count c₀ := Nat.le_add_right ..
  obtain ⟨O,T,r,g⟩ := Strips.select o c₀.large.le c₀.pack size sort cov
  exact graph (s:=s) (c₀:=c₀) (I:=I) (name:=name) (A:=fun i a => A (r i a) a) (O:=O) (T:=T)
    ⟨b,u,free,fun _ _ => mem ..,fun _ _ => edge ..,fun _ _ _ => same ..,g⟩

def Paid (p : Plot.Parameters χ) (h n : ℕ) :=
  ∃ c : Settings p, Depot.Allowed h n (count c) (charge c h)

theorem paid (p : Plot.Parameters χ) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Paid p) (Agreement.Bound depth₀) := by
  obtain ⟨c,hc⟩ := Compass.settings_at p pz
  have v := Once.expense (count c) (u:=charge c) ((OneBand.density hc).mul (.const _))
  exact ⟨_,v,fun _ _ b => ⟨c,Depot.allowed ((by decide : 2 ≤ 3).trans (Nat.le_add_left _ _)) b⟩⟩

end
end Voronoi.Gain
