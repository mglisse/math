import Voronoi.SpotMoves.Slice

/-!
# A clock of disjoint contact intervals for each physical pair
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


variable [LinearOrder ι]

/-- At each time on a pair's list we retain the request that produced
the mark. Times belonging to that pair have disjoint contact intervals. -/
structure Marked (A : Finset R3) (S : Sample R3 (some d)) (w : R3 → ℕ)
    (u : ι → R3) (P : S.label × S.label → Finset ι)
    (r : S.label × S.label → ι → Finset S.label) : Prop where
  hit : ∀ l, ∀ t ∈ P l, S.Hit (r l t) l.1 l.2
  mark : ∀ l, ∀ t ∈ P l, u t ∈ Anchors.feet S (r l t)
  line : ∀ l, Intervals A w (P l) (Anchors.feet S ∘ r l)

variable {Y₁ : Fin (length D b) → Z → ι}

theorem Marked.select (a : Marked A S w u P r) (g : Compatible (Spots.parts f small flags) 0 w)
    (pk : Packing R3 (16^4+2) D) (v : Distances V O (mapped u Y₁) K) (k : 1 < K)
    (m : ∀ i z, Y₁ i z ∈ P (l z)) (i : Fin b) (z : Z) :
    ∃ t ∈ P (l z), ∀ x ∈ Anchors.feet S (r (l z) t),
      dist (u (Y₁ (first D i) z)) (O z) ≤ 8*dist x (O z) ∧
        dist x (O z) ≤ 5*dist (u (Y₁ (last D i) z)) (O z) := by
  have sub : marks D Y₁ z i ⊆ P (l z) := by
    intro t h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact m _ _
  obtain ⟨t,h,b⟩ := SpotBands.shell g pk (v.pos (first D i) z) (v.pos (last D i) z) _
    ((a.line (l z)).sub sub) (big v k z i)
    (fun t h => ⟨u t,a.mark _ _ (sub h),range v k z i h⟩)
  exact ⟨t,sub h,b⟩

end
end Voronoi.SpotMoves
