import Voronoi.SpotMoves.Moves

/-!
# The local graph test for point lists
-/

namespace Voronoi.SpotMoves

open Finset Exponent Exponent.Count Nearest Exponent.Spatial CoreTable PlaneCopies Compression Anchors Orders.Space NodeRings
open scoped Classical
noncomputable section

variable {d n m b h L J k q D : ℕ} {S : Sample R3 (some d)}
variable {Z β ι : Type} {V : Bool → Z → β} {e z : Z}
variable {K G ε : ℝ} {a : Bool} {i j : Fin n} {u : ι → R3}
variable {O : Z → R3} {X : Fin n → Z → R3} {Y : Fin n → Z → ι}
variable {A : Finset R3} {f : Anchors.Grid A} {w : R3 → ℕ}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {P : S.label × S.label → Finset ι}
variable {r : S.label × S.label → ι → Finset S.label} {l : Z → S.label × S.label}


variable {X₁ : Fin (length D b) → Z → R3} {Y₁ : Fin (length D b) → Z → ι}
variable {T : Table S Z b}

variable [LinearOrder ι] [Fintype ι] [Nonempty ι]

theorem test (a : Marked A S w u P r) (g : Compatible (Spots.parts f small flags) 0 w)
    (pk : Packing R3 (16^4+2) D) (k : 1 < K) (big : 1000 ≤ ε*K)
    (t : RadialMoves.Test d L h b J ε) (size : S.n ≤ 2^h) (card : Fintype.card ι ≤ 2^h) :
    LocalRings.Geometric (fun _ => u) P L (length D (b+1)) J (16*K) := by
  intro Z β _ p V R sz copies seq obs
  obtain ⟨T,O,v⟩ := a.moves g pk k big copies seq obs
  have x := t (PlaneCopies.enough_of_card (α:=S.label) size card sz) v (Nat.le_succ b)
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at x

end
end Voronoi.SpotMoves
