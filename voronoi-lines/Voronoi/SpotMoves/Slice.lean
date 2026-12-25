import Voronoi.SpotMoves.Times

/-!
# Counting distinct marks in a block of separated distances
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


def mapped (u : ι → R3) (Y : Fin n → Z → ι) := fun i z => u (Y i z)
variable [LinearOrder ι]

def marks (D : ℕ) (Y : Fin (length D b) → Z → ι) (z : Z) (i : Fin b) :=
  univ.image fun t : Fin (12*D+1) => Y (atIndex i t) z

theorem mono (v : Distances V O X K) (k : 1 < K) (z : Z) :
    StrictMono (fun i => dist (X i z) (O z)) :=
  fun i j l => lt_of_lt_of_le (lt_mul_of_one_lt_left (v.pos _ _) k)
    (v.later false z z rfl i j l)

variable {Y₁ : Fin (length D b) → Z → ι}

theorem big (v : Distances V O (mapped u Y₁) K) (k : 1 < K) (z : Z) (i : Fin b) :
    12*D < (marks D Y₁ z i).card := by
  have g : Function.Injective (fun t : Fin (12*D+1) => Y₁ (atIndex i t) z) := by
    intro t l eq
    exact inject i ((mono v k z).injective (congrArg (fun x => dist (u x) (O z)) eq))
  rw [marks,card_image_of_injective _ g,card_univ,Fintype.card_fin]
  exact Nat.lt_succ_self _

theorem range (v : Distances V O (mapped u Y₁) K) (k : 1 < K) (z : Z) (i : Fin b)
    {t : ι} (h : t ∈ marks D Y₁ z i) :
    dist (u (Y₁ (first D i) z)) (O z) ≤ dist (u t) (O z) ∧
      dist (u t) (O z) ≤ dist (u (Y₁ (last D i) z)) (O z) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact ⟨(mono v k z).monotone (inside i j).1,(mono v k z).monotone (inside i j).2⟩

end
end Voronoi.SpotMoves
