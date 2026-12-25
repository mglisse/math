import Voronoi.DiameterBoxes.Inner

/-!
# Two positions for arbitrary directions on a diameter band
-/

namespace Voronoi.DiameterBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget DiameterRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c ε η θ : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)} {A : Scheme d}

def length (A : Scheme d) (m k h : ℕ) :=
  DiameterRows.length A + BoxKeys.length d m k h
def cost (A : Scheme d) (m k L h : ℕ) :=
  DiameterRows.cost A L + BoxKeys.cost d m k L h

/-- Only the outer contact position needs more than a constant number
of observations. The inner normal position determines the radius band. -/
theorem combine (v : Scope A S) (N : Synchrony.Net k) (paths : LinearSlice.Paths m) (h L : ℕ) :
    Realizes S.M (Guard.band S) (R3 × R3) h L (length A m k h) (cost A m k L h) A.K := by
  obtain ⟨p,r⟩ := boxes (S:=S) (by norm_num : (0:ℝ) < 2) (fun _ m => (v.diam _ m).2)
  have k₀ : 1000000 ≤ A.K := by linarith only [A.reset.size.large,A.reset.size.wide]
  apply LocalKeys.Test.refine (BoxKeys.test r k₀ N paths h L) A.high.gap (DiameterRows.pos A)
  letI : DecidableEq R3 := fun _ _ => Classical.propDecidable _
  intro i _
  have sub : Overlay.fiber S.M p i ⊆ S.M := filter_subset _ _
  apply inner_test (v.sub sub) h L (O:=p i)
  intro j m x f
  obtain ⟨l,e⟩ := mem_filter.mp m
  rw [← e]
  exact r.near _ l _ f

end
end Voronoi.DiameterBoxes
