import Voronoi.Strips.Reverse
import Voronoi.Compass.Extract

/-!
# From an ordered table to a branch of the short pair test
-/

namespace Voronoi.Compass

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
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

namespace Settings
variable (c₀ : Settings p)

def length := Strips.steps c₀.D (3*(2*c₀.rows)+1)+3
def cost (h : ℕ) := Orders.density (c₀.fee h)

theorem slow_cost : Repetition.Small c₀.cost := Repetition.Small.costs c₀.slow.density

theorem many : 3 ≤ c₀.length := Nat.le_add_left _ _

end Settings

theorem select (c₀ : Settings p) (ord : Branches.Traversal w)
    (test : Test (s:=s) I q₀ step)
    {A : Fin c₀.length → E₀ → Finset S.label}
    (mem : ∀ i a, A i a ∈ I) (edge : ∀ i a, f.R.short (A i a) = a.val)
    (together : ∀ i j a, q₀ (A i a) ≤ s.bottom (A j a))
    (sorted : Horizon.Ordered w q₀ A)
    (follow : ∀ i j, j < i → ∀ a, step (A i a) (A j a)) :
    Timeline.Cheap E₀ (c₀.cost (levels S.n)) := by
  rcases E₀.eq_empty_or_nonempty with z|u
  · exact Horizon.empty z _
  letI : Nonempty ↥E₀ := Finset.nonempty_coe_sort.mpr u
  have cov : Horizon.Covered q₀ (contact f) A := by
    intro i j a e
    have v := inside s (test.sub (mem j a)) (together i j a) e
    exact v.trans (mul_le_mul_of_nonneg_right (by norm_num) (q₀ _).pos.le)
  have g : Strips.steps c₀.D (3*(2*c₀.rows)+1) ≤ c₀.length := Nat.le_add_right ..
  obtain ⟨O,T,b,r⟩ := Strips.select ord c₀.large.le c₀.pack g sorted cov
  have v : Visits s c₀ q₀ step I (fun i a => A (b i a) a) O T := by
    refine ⟨test,fun _ _ => mem ..,fun _ _ => edge ..,r,?_⟩
    intro i j l a
    have z := Strips.reverse r c₀.large ord sorted together a l
    have y := Ramp.strict (s:=s) (r.strict c₀.large l a a)
    exact ⟨(edge _ _).trans (edge _ _).symm,
      lt_of_le_not_ge (Node.compare (together (b j a) (b i a) a) (together (b i a) (b i a) a) y.le)
        (fun h => y.not_ge (Node.higher h)),together ..,follow _ _ z a⟩
  exact v.graph le_rfl

end
end Voronoi.Compass
