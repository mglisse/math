import Voronoi.Slide.Graph

/-!
# Paying for both classes at the fine nodes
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

theorem cells (V : Motion χ) (o : Branches.Traversal w)
    (q : Spatial.Packing (R3 × ℝ) (64*10^30+2) D₁)
    (b : Depot.Allowed (levels S.n) n (count V D₁) (pay V (levels S.n)))
    (d : ∀ i ∈ I, Seen s i) :
    Fine.Cells I f.R s.fine w s.coarse (Guard.band S) (levels S.n) n := by
  have t (e) ⦃i⦄ (mi : i ∈ I) ⦃j⦄ (mj : j ∈ I) (a : f.R.long e i = f.R.long e j)
      (g : s.coarse i = s.coarse j) := Sentry.pair (d _ mi) (d _ mj) a g
  exact ⟨⟨_,_,b,fun e => graph V o q (t e)⟩,
    fun e _ mi _ mj a g u => (t e mi mj a g).equal u,
    fun e _ mi _ mj a g u => (t e mi mj a g).band u.le⟩

def Paid (p : Plot.Parameters χ) (h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Walks w w' →
      Fine.Tests S.M f.R s.coarse s.fine w w' (Seen s) (Guard.band S) h n

theorem paid (p : Plot.Parameters χ) (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Paid p) (Agreement.Bound depth₀) := by
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) (64*10^30+2)
  have c := Once.expense (count V D) (OneBand.density (pv V.need))
  obtain ⟨_,u,k⟩ := Compass.paid p 0 pz
  refine ⟨_,c.add u,?_⟩
  rintro h n l S f s w w' rfl o
  have a : Depot.Allowed (levels S.n) n (count V D) (pay V (levels S.n)) :=
    Depot.allowed (Nat.le_add_left _ _) ((Nat.le_add_right ..).trans l)
  have z := k _ _ ((Nat.le_add_left ..).trans l)
  exact ⟨fun _ _ => cells V o.left q a,fun _ _ => cells V o.right q a,
    fun _ mi x => Sentry.short z rfl o.left mi x⟩

end
end Voronoi.Slide
