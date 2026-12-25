import Voronoi.AccountRows.Price

/-!
# Uniform estimate for a fixed choice of signs and residue classes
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

theorem count (cfg : StationRows.Setup d M J H G δ) (pc : c ≤ δ)
    (p₀ : Rising.Units P₀ c ε η R 1) :
    ∃ h, Rate .height 1 h ∧ ∀ n,
      Guard.Pays (χ:=some d) (fun S => Accounts.Ready S c R n) h := by
  obtain ⟨f,s,y⟩ := TopPins.by_paths cfg pc p₀
  obtain ⟨u,v,q⟩ := SquareBand.samples (some d)
  obtain ⟨l,m,w⟩ := PathScales.valid (d:=d)
  obtain ⟨g,b,z⟩ := GuideRows.price cfg pc ε η R
  refine ⟨_,(small v m b).mul s,?_⟩
  rintro n S ⟨a,t,b,x,y₁,z₁,g,o,o',o₁,o₂,w₀,B,U,F⟩
  exact y S a t _ U (carry B p₀ U F q w z)

end
end Voronoi.AccountRows
