import Voronoi.Accounts.Count
import Voronoi.GuideRows.Price
import Voronoi.PathScales.Radius
import Voronoi.SquareBand.Square

/-!
# Combining both accounts at a cell
-/

namespace Voronoi.AccountRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies Tier Accounts Sheets
open scoped Classical
noncomputable section

variable {d : ℕ}
variable {S : Sample R3 (some d)} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {q : ↥S.M → Node f} {o₁ o₂ : Bool} {K₀ D₀ D₁ n₀ J M : ℕ}
variable {c ε η R H G δ : ℝ} {B₀ : Stations.Data S.label}
variable {P₀ : Angles (some d)} {a₁ a₂ a₃ : ℕ → ℕ} {w₀ : ℕ → ℝ}

def price (h : ℕ) (u v w : ℕ → ℕ) :=
  Markers.amount (u h) (v h) (w h)*2 + 1

theorem carry (d₂ : Book S a t n b x y z g o o' o₁ o₂)
    (p₀ : Rising.Units P₀ c ε η R 1) (group : Paths.Group S c R a t)
    (fixed : Sheets.Fixed S a b w₀)
    (one : Guard.Pays (χ:=some d) Precision.law.applies a₁)
    (each : Guard.Pays (χ:=some d) (Subsets.Valid TwoScales.in_band) a₂)
    (both : GuideRows.Pays d c ε η R a₃) :
    Powers.Carry S t (price (levels S.n) a₁ a₂ a₃) := by
  obtain ⟨X,f,p,q,w⟩ := Tilted.tree d₂.routes
  obtain ⟨B,h⟩ := Powers.prepare p₀ group (Tilted.plan d₂.routes)
  obtain ⟨s₀,pl⟩ := Guides.plot w fun i => And.intro (d₂.first i).hit (d₂.first i).short
  have book := d₂.page (u:=p) (fun i _ => (w i).localize le_rfl (w i).scan.low)
  have byIndex := Sheets.fixed book fixed one
  have byRadius := Accounts.radius book each
  refine ⟨_,_,Tilted.plan d₂.routes,X,f,p,q,fun i => (w i).scan,?_⟩
  unfold price
  apply Sheets.supply w (fun i => d₂.routes.size3 i.property)
  intro H
  obtain ⟨s,u,v,t₀⟩ := Sheets.ledger book w H
  have z₀ := both (d₂.column t₀.here) (d₂.flip.column t₀.there)
    t₀.location t₀.short t₀.left t₀.right
    (unit_sub (d:=b) byIndex _) (unit_sub byRadius _) (pl.sub (subset_univ _)) h
  refine z₀.trans ((Nat.mul_le_mul_right _ (Sheets.archive_size H)).trans_eq ?_)
  ring

end
end Voronoi.AccountRows
