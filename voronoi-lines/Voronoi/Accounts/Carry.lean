import Voronoi.Accounts.Band

/-!
# The price of an inner cover
-/

namespace Voronoi.Accounts

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}
variable {c ε η R J : ℝ} {M q₀ l₀ n₀ D₀ : ℕ} {e : Bool} {π : ℕ → ℕ}
variable {F G : S.label → S.label → Prop} {W₀ : Chords.Table S n₀}
variable {B₀ : Stations.Data S.label} {I : Finset (S.label × S.label)}
variable {q : ↥S.M → Node f} {U₀ : Finset S.label} {P₀ : Angles χ}
open Sheets
variable {o₁ o₂ : Bool} {K₀ : ℕ} {a₁ a₂ : ℕ → ℕ} {w₀ : ℕ → ℝ}

namespace Book
variable (d : Book S a t n b x y z g o o' o₁ o₂)
include d

theorem flip : Book S a t n b y x z g o₁ o₂ o o' :=
  ⟨d.routes,d.bands,d.thin,d.times,d.second,d.first⟩

theorem column (p : Placed S t A u) : Column S a t A n b (Accounts.band S) x y z u g o o' :=
  ⟨d.bands.sub (subset_univ _),fun _ _ => d.thin _,
    ⟨d.times.atMost,fun i _ j _ => d.times.far i (mem_univ _) j (mem_univ _)⟩,
    p,fun i _ => d.first i⟩

theorem page (p : Placed S t univ u) : Page S a t n b x y z :=
  ⟨d.routes,d.bands,(d.column p).side,(d.flip.column p).side⟩

theorem carry (V : Motion χ) (p₀ : Rising.Units P₀ c ε η J 1)
    (group : Paths.Group S c J a t) (fixed : Fixed S a b w₀)
    (one : Guard.Pays (χ:=χ) Precision.law.applies a₁)
    (each : Guard.Pays (χ:=χ) (Subsets.Valid TwoScales.in_band) a₂)
    (test : Stations.AngleTest (χ:=χ) c M π) (large : 201 ≤ R)
    (step : 20100 < ε/100000*R)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (free : Spatial.Packing (R3 × ℝ) 1600 D)
    (sz : Anchors.amount 0 D₀ (Annular.size V M+1) ≤ n₀) :
    Powers.Carry S t (Annular.price D n₀ (levels S.n) (a₁ (levels S.n)) (a₂ (levels S.n))
      (Annular.cost V M π (levels S.n))) := by
  obtain ⟨X,f,p,q,w⟩ := Tilted.tree d.routes
  obtain ⟨B,h⟩ := Powers.prepare p₀ group (Tilted.plan d.routes)
  obtain ⟨s₀,pl⟩ := Guides.plot w fun i => And.intro (d.first i).hit (d.first i).short
  have book := d.page (u:=p) (fun i _ => (w i).localize le_rfl (w i).scan.low)
  have byIndex := Sheets.fixed book fixed one
  have byRadius := Accounts.radius book each
  refine ⟨_,_,Tilted.plan d.routes,X,f,p,q,fun i => (w i).scan,?_⟩
  apply Sheets.supply w (fun i => d.routes.size3 i.property)
  intro H
  obtain ⟨s,u,v,t₀⟩ := Sheets.ledger book w H
  have z₀ := Annular.count V (d.column t₀.here) (d.flip.column t₀.there)
    t₀.location t₀.short t₀.left t₀.right
    (unit_sub (d:=b) byIndex _) (unit_sub byRadius _) h test large step
    (pl.sub (subset_univ _)) pack free sz
  refine z₀.trans ((Nat.mul_le_mul_right _ (Sheets.archive_size H)).trans_eq ?_)
  ring

end Book

end
end Voronoi.Accounts
