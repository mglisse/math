import Voronoi.Annular.Count
import Voronoi.Sheets.Count
import Voronoi.TwoScales.Radius

/-!
# Charging a single dyadic radius band to its actual pairs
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

def band (S : Sample R3 χ) (i : ↥S.M) := Guard.band S i.val

theorem radius (d : Page S a t n b x y z)
    (cost : Guard.Pays (χ:=χ) (Subsets.Valid TwoScales.in_band) π) :
    UnitCost univ (Accounts.band S) x y z (π (levels S.n)) := by
  intro B _ m h
  have v₀ : Subsets.Valid TwoScales.in_band (S.within (marks B) (marks_sub B)) := by
    refine ⟨m,?_⟩
    intro i hi u hu
    obtain ⟨j,l,rfl⟩ := mem_image.mp (show i ∈ marks B from hi)
    change ‖(S.L u).residual (S.X j.val)‖ ∈ Set.Icc ((2:ℝ)^m) _
    rw [(S.s.mark _ j.property).radius _ hu,← h j l]
    exact Dyadic.band (S.positive_r _ j.property) rfl
  have v₁ := cost _ v₀
  rw [mul_comm]
  exact ((marks_size B).symm.le.trans v₁).trans (Nat.mul_le_mul_right _ (pairs d B))

theorem unit_sub {γ : Type} {d : ↥S.M → γ}
    (c : UnitCost univ d x y z K) (B : Finset ↥S.M) : UnitCost B d x y z K :=
  fun _ _ => c _ (subset_univ _)

structure Book (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (n : ℕ) (b : ↥S.M → ℕ) (x y z : ↥S.M → S.label)
    (g : Frame R3) (o o' o₁ o₂ : Bool) : Prop where
  routes : Tilted.Routes S a t
  bands : Bands S a univ n b
  thin : ∀ i, ceiling (b i)^2*a i.val ≤ 1
  times : Times S univ (Accounts.band S)
  first : ∀ i, Beacons.Entry S a t i.val (x i) (y i) (z i) (power n (b i)) g o o'
  second : ∀ i, Beacons.Entry S a t i.val (y i) (x i) (z i) (power n (b i)) g o₁ o₂

end
end Voronoi.Accounts
