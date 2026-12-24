import Voronoi.Transit.Long
import Voronoi.Once.Calendar
import Voronoi.Climb.Long

/-!
# Separated step estimates on all three marked pairs
-/

namespace Voronoi.Climb

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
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
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}

structure Setup (p : Plot.Parameters χ) (V : Motion χ) where
  steps : ℕ
  fee : ℕ → ℕ
  slow : Slow fee
  test : Stations.AngleTest (χ:=χ) p.c steps fee
  ratio : ℝ
  large : 10^30 ≤ ratio
  gap : 20100 < p.ε/100000*ratio
  count : ℕ
  pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 ratio+2) count

theorem setup_at {depth₀ : ℕ} (p : Plot.Parameters χ) (V : Motion χ)
    (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    ∃ c : Setup p V, Agreement.Bound depth₀ c.fee := by
  obtain ⟨n,g,h,test⟩ := Synchrony.local_test_at p.angles pz p.units.pos p.units.low
  let R := max (10^30) (20200/(p.ε/100000))
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2)
  have pe := p.units.pe
  have v := (div_le_iff₀' (by positivity : 0 < p.ε/100000)).mp (le_max_right (10^30) _ :
    20200/(p.ε/100000) ≤ R)
  exact ⟨⟨n+1,g,h.slow,test,R,le_max_left ..,lt_of_lt_of_le (by norm_num) v,D,r⟩,
    Recursive.earlier h⟩

theorem setup (p : Plot.Parameters χ) (V : Motion χ) : Nonempty (Setup p V) := by
  obtain ⟨c,_⟩ := setup_at p V p.angles.slow.iterated
  exact ⟨c⟩

namespace Setup
variable (v : Setup p V)

def shortRows := Early.length V v.count (Leaps.size V v.steps)
def longRows := Early.length V v.count (Leaps.longSize V v.steps 68719476736)
def price := fun h => 2 * Early.cost V (Leaps.cost V v.steps v.fee) h
def other := fun h => 2 * Early.cost V (Leaps.longCost V v.steps 68719476736 v.fee) h

theorem short_small : Repetition.Small v.price :=
  (Repetition.Small.const 2).mul (.costs (Early.slow V (Leaps.slow V _ v.slow)))

theorem long_small : Repetition.Small v.other :=
  (Repetition.Small.const 2).mul (.costs (Early.slow V (Leaps.slow_long V _ _ v.slow)))

theorem short_part (r : Path s q₁ d₁) (ord : Branches.Traversal w)
    {q : Finset S.label → s.Cell} (le : ∀ i ∈ S.M, q i ≤ q₁ i) :
    Double.Separated S.M (w ∘ q) (w ∘ s.bottom) f.R.short v.shortRows
      (v.price (levels S.n)) := by
  obtain ⟨B,h⟩ := Powers.prepare p.units f.group (Tilted.plan f.data.routes)
  exact first_steps ord (Leaps.earlySteps V r.trails h s.signed.caps v.test
    (by linarith only [v.large]) v.gap ord v.pack le_rfl) le

theorem long_part (ord : Branches.Traversal w) (e : Bool) :
    Double.Separated S.M (w ∘ s.first) (w ∘ s.bottom) (f.R.long e) v.longRows
      (v.other (levels S.n)) := by
  obtain ⟨B,h⟩ := Powers.prepare p.units f.group (Tilted.plan f.data.routes)
  exact long_steps ord (Leaps.earlyLongSteps V (trails s e) h (by decide)
    v.test v.large v.gap ord v.pack le_rfl)

end Setup

end
end Voronoi.Climb
