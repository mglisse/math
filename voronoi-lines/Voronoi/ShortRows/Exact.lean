import Voronoi.ShortRows.Combine
import Voronoi.Flight.Transfer

/-!
# Retaining the specified centers on a subset of marks
-/

namespace Voronoi.ShortRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {χ : Option ℕ}

theorem exacts {G : Sample R3 → Prop} {L : Finset (AffineSubspace ℝ R3)}
    [LinearOrder ↥L] (n : 1 ≤ Fintype.card ↥L) {A : ↥L → Site R3}
    (h : ∀ i : L, Set.range (A i).atStation = (i.val : Set R3))
    (sk : Skew A) (pk : 1 ≤ k) (cap : k ≤ 2)
    {M B : Finset (Finset ↥L)} {X : Finset ↥L → R3}
    (exacts : ∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I))
    (keep : Flight.Preserved G M X) (sub : B ⊆ M) (ht : ∀ i ∈ B, i.card = k+2) :
    retained G n sk pk cap B := by
  have choose (i) (m : i ∈ B) :
      i.card = k+2 ∧ ∃ Y r d, Mark A i Y r d ∧ Y = X i := by
    have l := ht i m
    have b : Exact A i (X i) := fun x => ((exacts i (sub m)).2 x).trans
      ((Lines.nearest_iff h x).trans (Nearest.exact_winners A (X i) x))
    have z : Leads none A i (X i) := b
    obtain ⟨r,d,w⟩ := z.mark (fun _ _ _ _ ne => sk.feet ne _) (by omega)
    exact ⟨l,X i,r,d,w,rfl⟩
  obtain ⟨U,u,many,s,w⟩ := color_marks (Q:=fun i Y _ => Y = X i) sk cap choose
  exact ⟨U,u,many,s,keep n A h sk k pk cap U (u.trans sub) s w⟩

end
end Voronoi.ShortRows
