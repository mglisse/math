import Voronoi.SpotMoves.Marked

/-!
# Selecting one whole event per block on every edge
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

variable [Fintype Z]

structure Chosen (T : Table S Z b) (V : Bool → Z → β) (L D : ℕ)
    (O : Z → R3) (X₁ : Fin (length D b) → Z → R3) (K : ℝ) : Prop
    extends Seen T V univ L, Distances V O X₁ K where
  range : ∀ i e a,
    dist (X₁ (first D i) e) (O e) ≤ 8*dist (contact T i e a) (O e) ∧
      dist (contact T i e a) (O e) ≤ 5*dist (X₁ (last D i) e) (O e)

variable [LinearOrder ι]

theorem Marked.pick (a : Marked A S w u P r) (g : Compatible (Spots.parts f small flags) 0 w)
    (pk : Packing R3 (16^4+2) D) (v : Distances V O (mapped u Y₁) K) (k : 1 < K)
    (m : ∀ i z, Y₁ i z ∈ P (l z)) {v₀ : Z → ι} (h : ∀ z, v₀ z ∈ P (l z))
    (p : StarTriples.Bounded V l univ L) :
    ∃ T : Table S Z b, Chosen T V L D O (mapped u Y₁) K := by
  choose t y q using a.select g pk v k m
  let T : Table S Z b := ⟨l,fun z => r (l z) (v₀ z),fun i z => r (l z) (t i z)⟩
  refine ⟨T,⟨p,fun z _ => a.hit _ _ (h z),fun z _ i => a.hit _ _ (y i z)⟩,v,?_⟩
  intro i e o
  have b := a.hit _ _ (y i e)
  exact q i e (contact T i e o) (mem_feet (b.mem_of (by
    cases o
    · exact .inl rfl
    exact .inr rfl)))

end
end Voronoi.SpotMoves
