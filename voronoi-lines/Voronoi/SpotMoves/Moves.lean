import Voronoi.SpotMoves.Wide

/-!
# Reading radial movement from a geometric test on the clock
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

open LocalGrid Endpoint

variable [LinearOrder ι] [Nonempty ι] [Fintype Z]
variable {p : Z → Name S.label ι} {R : Z → Annuli (length D b) (16*K)}

theorem Marked.moves (a : Marked A S w u P r) (g : Compatible (Spots.parts f small flags) 0 w)
    (pk : Packing R3 (16^4+2) D) (k : 1 < K) (big : 1000 ≤ ε*K)
    (copies : CopiesAt p V L) (seq : LocalRings.Ordered V R)
    (obs : ∀ e, Witnessed (fun _ => u) P (R e) (p e)) :
    ∃ (T : Table S Z b) (O : Z → R3), RadialMoves.Moves T V univ L O ε := by
  choose v h l using fun e => (obs e).1
  choose x y m using fun i e => (obs e).2 i
  have t : Selected u p R (u ∘ v) (mapped u x) := ⟨l,fun e i => m i e⟩
  obtain ⟨T,q⟩ := a.pick g pk (t.ordered k.le copies seq) k y h (StarTriples.from_tags copies)
  exact ⟨T,_,q.moves k big⟩

end
end Voronoi.SpotMoves
