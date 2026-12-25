import Voronoi.SpotLists.Rank

/-!
# Disjoint requests give the marked occurrences of the radial test
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}

variable [LinearOrder ι]

theorem marks (sub : ∀ i ∈ I, feet S i ⊆ A)
    (hit : ∀ i ∈ I, S.Hit i (e i).1 (e i).2) (j : I₁ ⊆ I)
    (v : CellLists.Apart I₁ l.left l.right e) (c : Clock I₁ l.right t)
    (a : ∀ i ∈ I₁, u (t i) ∈ feet S i) :
    ∃ r, SpotMoves.Marked A S l.rank u (entries I₁ e t) r := by
  choose! r m x y using fun p z (h : z ∈ entries I₁ e t p) => mem_entries.mp h
  have g p z (h : z ∈ entries I₁ e t p) : u z ∈ feet S (r p z) :=
    (show u (t (r p z)) = u z from congrArg u (y p z h)) ▸ a _ (m p z h)
  refine ⟨r,?_,g,fun p => ⟨fun z h => ⟨_,g p z h⟩,
    fun z h => sub _ (j (m _ _ h)),?_⟩⟩
  · intro p z h
    have d := hit _ (j (m p z h))
    rwa [x p z h] at d
  intro b h q n lt X hX Y hY
  have i := m _ _ h
  have k := m _ _ n
  have d := (c.lt i k).mp ((y _ _ h).trans_lt (lt.trans_eq (y _ _ n).symm))
  exact (l.inner _ (j i) _ hX).2.trans_lt ((v _ i _ k
    ((x _ _ h).trans (x _ _ n).symm) d).trans_le (l.inner _ (j k) _ hY).1)

end
end Voronoi.SpotLists
