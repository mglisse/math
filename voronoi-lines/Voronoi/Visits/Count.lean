import Voronoi.Visits.Bands
import Voronoi.Flight.Coordinates

/-!
# A bound linear in the number of local ranges
-/

namespace Voronoi.Visits

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α : Type} {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {e : S.label × S.label} {k n b D m : ℕ} {u v : ℕ → ℕ}
variable {X Y Z : R3} {d h r c σ K A B H : ℝ} {a : ℤ}

def Cost (m : ℕ) (S : Sample R3 χ) := ∃ L, m = L+1 ∧ Subsets.Listed S (band S) L

theorem cost (h : Ranges K m S) (big : K ≤ 2^n) : Cost (m*(n+1)+1) S :=
  ⟨_,rfl,listed big h⟩

theorem uniform :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) m, Cost m S →
      S.M.card ≤ (support S.M).card * (m*f (levels S.n)) := by
  obtain ⟨f,p,c⟩ := Subsets.count (β:=ℤ) (P:=test) stable valid
  refine ⟨f,p,?_⟩
  rintro S _ ⟨m,rfl,h⟩
  exact c S _ m (assigned S) h

theorem bound (K : ℝ) (m : ℕ) : Guard.Bound (χ:=χ) (Ranges K m) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  obtain ⟨f,q,r⟩ := uniform
  exact ⟨_,(Repetition.Small.const (m*(n+1)+1)).mul q,fun S t => r S _ (cost t h.le)⟩

theorem price :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ R3)).Pairwise
      (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → R3,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    ∀ m : ℕ, Flight.Preserved (Cost m) M X →
    (M.card : ℝ) ≤ C * (m * (M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Flight.transfer_factor (G:=Cost) uniform

end
end Voronoi.Visits
