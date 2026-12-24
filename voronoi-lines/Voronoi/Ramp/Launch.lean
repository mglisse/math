import Voronoi.Strips.Reverse
import Voronoi.Ramp.Graph

/-!
# Access on both long pairs at their coarse cells
-/

namespace Voronoi.Ramp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Horizon
variable {W₀ : Chords.Table S m}

def count (c : Climb.Setup p V) (D : ℕ) :=
  Strips.steps D (3*Powers.rows V c.steps+1)+2

theorem repeated (c : Climb.Setup p V) (s : Scene f) {w : s.Cell → ℕ} (ord : Branches.Traversal w)
    (q : Spatial.Packing (R3 × ℝ) (64*Horizon.gap c.ratio+2) D₁)
    (e : Bool) : Depot.Repeated S.M s.coarse s.leaf (f.R.long e) w (count c D₁)
      (Powers.cost V c.steps c.fee (levels S.n)) := by
  intro E A mem edge together sorted
  rcases E.eq_empty_or_nonempty with z|u
  · exact Horizon.empty z _
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr u
  have cov : Horizon.Covered s.coarse (position f) A := by
    intro i j x _
    have a := s.near (mem j x) (together i j x)
    change dist _ (f.pos _) ≤ _
    linarith only [a,(s.coarse (A i x)).pos]
  have v : Strips.steps D₁ (3*Powers.rows V c.steps+1) ≤ count c D₁ := Nat.le_add_right _ _
  obtain ⟨O,T,b,r⟩ := Strips.select ord (by linarith only [c.large]) q v sorted cov
  have y : Rows s e (fun t a => A (b t a) a) O T c.ratio :=
    ⟨fun _ _ => mem _ _,fun _ _ => edge _ _,fun _ _ _ => together _ _ _,r,c.large⟩
  exact graph c y le_rfl

def Launch (p : Plot.Parameters χ) (F h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Walks w w' →
      Double.Launch S.M f.R s.coarse s.fine s.bottom s.leaf s.first w w' h F n

theorem launch (p : Plot.Parameters χ) (V : Motion χ) (F : ℕ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Launch p F) (Agreement.Bound depth₀) := by
  obtain ⟨c,hc⟩ := Climb.setup_at p V pz
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) (64*Horizon.gap c.ratio+2)
  have pay := Once.expense (count c D) (Powers.cost_at V pv c.steps hc)
  obtain ⟨v,u,d⟩ := Climb.offer p V F pv pz
  refine ⟨_,u.add pay,?_⟩
  rintro h n l S f s w w' rfl ord
  have a := d _ _ ((Nat.le_add_right ..).trans l) s rfl ord
  exact a.launch ⟨_,_,Depot.allowed (Nat.le_add_left _ _)
    ((Nat.le_add_left ..).trans l),repeated c s ord.left q⟩

end
end Voronoi.Ramp
