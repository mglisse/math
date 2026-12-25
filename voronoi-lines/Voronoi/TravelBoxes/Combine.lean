import Voronoi.TravelBoxes.Inner

/-!
# Combining contact and normal positions with additive costs
-/

namespace Voronoi.TravelBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)}

def length (A : NormalRows.Scheme d M c K) (m k h : ℕ) :=
  NormalRows.length A h + BoxKeys.length d m k h
def cost (A : NormalRows.Scheme d M c K) (m k L h : ℕ) :=
  NormalRows.cost A L h + BoxKeys.cost d m k L h

variable (A : NormalRows.Scheme d M c K) (v : Scope S U D H M c)
include A v

/-- Both positions are obtained without a preliminary coloring. The
normal position can be chosen independently in every contact box. -/
theorem combine (N : Synchrony.Net k) (paths : LinearSlice.Paths m) (h L : ℕ) :
    Realizes S.M (Guard.band S) (R3 × R3) h L (length A m k h) (cost A m k L h) K := by
  obtain ⟨p,r⟩ := boxes v.pos v.short
  have k₀ : 1000000 ≤ K := by linarith only [A.sizes.large,A.sizes.wide]
  apply LocalKeys.Test.refine (BoxKeys.test r k₀ N paths h L) A.sizes.one (NormalRows.pos A h)
  letI : DecidableEq R3 := fun _ _ => Classical.propDecidable _
  intro i _
  have sub : Overlay.fiber S.M p i ⊆ S.M := filter_subset _ _
  apply inner_test A (v.sub sub) h L (O:=p i)
  intro j m x f
  obtain ⟨l,e⟩ := mem_filter.mp m
  rw [← e]
  exact r.near _ l _ f

end
end Voronoi.TravelBoxes
