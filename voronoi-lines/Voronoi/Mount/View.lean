import Voronoi.Mount.References

/-!
# A common spatial annulus test for the original pairs
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem view {A : Annuli m (16*K)} (o : 1 ≤ K)
    (base : u ∈ pairs S (labels e)) (small : ∀ a, lengthAt p.place e u a ≤ A.core)
    (near : dist (p.atMark u) (p.key i) ≤ A.core)
    (big : ∀ k, p.R ≤ A.lo k) (t : Witnessed p.place (pairs S) A e) :
    (enlarge o A).record (occurrences S.M) p.key i (labels e).1 (labels e).2 := by
  refine ⟨⟨mark S u,mem_occurrences.mpr ⟨real_pair base,mem_pairs.mp base⟩,?_⟩,?_⟩
  · exact near.trans (show A.core ≤ 2*A.core by linarith only [A.core_pos])
  intro k
  obtain ⟨v,h,w⟩ := t.2 k
  exact ⟨mark S v,mem_occurrences.mpr ⟨real_pair h,mem_pairs.mp h⟩,
    p.observe o (small false) near (big k) (w false)⟩

end Base

end
end Voronoi.Mount
