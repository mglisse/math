import Voronoi.Slide.Tests

/-!
# Reduction to the two cases for the short chord
-/

namespace Voronoi.Slide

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
open Sentry Horizon
variable {Z₀ : s.Cell}

/-- The short pair can now specify a descendant of the fine cell.
It need only be known to lie above the bottom record. -/
def Remaining (p : Plot.Parameters χ) (F h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Walks w w' → Needle.Prices S f.t f.R n → Shelter.Clean f →
    ∀ J ⊆ S.M, ∀ (r : Finset S.label → s.Cell) (L : ℕ),
      (∀ i ∈ J, s.fine i ≤ r i ∧ r i ≤ s.bottom i) →
      units J f.R.short r ≤ L → Sight.Select J n (Double.Cases f.R s.coarse s.bottom
        w w' (Seen s) (Guard.band S) h F L n)

theorem sufficient (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : Needle.Uniform (Remaining p F) (Agreement.Bound depth₀)) :
    Needle.Uniform (Shelter.Tests p F) (Agreement.Bound depth₀) := by
  obtain ⟨g,b,z⟩ := ((Compass.wide p F pz).and (paid p V pv pz)).and y
  refine ⟨g,b,?_⟩
  intro h n a S f s w w' eq ord price clean
  obtain ⟨⟨u,v⟩,l⟩ := z h n a
  refine ⟨Seen s,?_,?_,?_,u s eq ord clean,v s eq ord,(s.localTravel price).1,
    l s eq ord price clean⟩
  · intro i mi
    obtain ⟨_,_,_,_,_,r,t,l⟩ := s.chain mi
    exact (l.trans t).trans r
  · intro i mi
    obtain ⟨_,_,r,t,l,_⟩ := s.chain mi
    exact (l.trans t).trans r
  intro e i mi j mj a l y
  exact Ramp.stretch s e mi mj a l (y.trans (s.chain mi).1)

theorem result (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : ∀ F, Needle.Uniform (Remaining p F) (Agreement.Bound depth₀)) :
    Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  Shelter.result V pv pz (fun _ => sufficient V pv pz (y _))

end
end Voronoi.Slide
