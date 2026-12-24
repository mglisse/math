import Voronoi.Tables.Test

/-!
# Counting the triples at just one logarithmic index
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

/-- Only families with a fixed index need a local estimate. -/
def One (A : Finset ↥S.M) (b : ↥S.M → ℕ) (x y z : ↥S.M → S.label) (K : ℕ) :=
  ∀ B ⊆ A, ∀ m, (∀ i ∈ B, b i = m) → B.card ≤ K *
    ((B.image (edge x y)).card + ((B.image (edge x z)).card + (B.image (edge y z)).card))

theorem One.sub (g : One A b x y z K) (l : B ⊆ A) : One B b x y z K :=
  fun _ d => g _ (d.trans l)

theorem One.local_bound {γ : Type} {v : ↥S.M → γ} (g : One A b x y z K)
    (same : ∀ i j, v i = v j → b i = b j) : Local A v x y z K := by
  intro t
  rcases (part A v t).eq_empty_or_nonempty with l|⟨j,hj⟩
  · rw [l,card_empty]; exact Nat.zero_le _
  unfold load Portions.read
  convert g (part A v t) (fun _ e => (part_iff.mp e).1) (b j) (fun i hi =>
    same i j ((part_iff.mp hi).2.trans (part_iff.mp hj).2.symm)) using 1
  congr!

theorem One.inside (g : One A b x y z K) (n) (s : ↥S.M → Node f) (R) :
    Local A (point n s R b) x y z K :=
  g.local_bound fun _ _ e => ((nested n s R).same.mp e).1

def Listed (A : Finset ↥S.M) (U : Finset ((S.label × S.label) × Node f))
    (x y : ↥S.M → S.label) (s : ↥S.M → Node f) :=
  ∀ i ∈ A, record x y s i ∈ U

theorem Listed.records (w : Listed A U x y s) : Records A U Prod.fst x y (record x y s) :=
  ⟨w,fun _ _ => rfl⟩

theorem Listed.sub (w : Listed A U x y s) (l : B ⊆ A) : Listed B U x y s :=
  fun _ d => w _ (l d)

theorem tally (w : Listed A U x y s) (g : Few A b (record x y s) m) (T : Finset ℕ) :
    ∑ t ∈ T, (read A b (edge x y) t).card ≤ m*U.card := by
  exact Portions.charge w.records.cover w.records.same (fun k _ => g k)

end
end Voronoi.Tables
