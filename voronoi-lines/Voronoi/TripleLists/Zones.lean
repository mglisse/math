import Voronoi.TripleLists.Last
import Voronoi.Batch.Division

/-!
# Reduction to the three geometric cases at one exponential
-/

namespace Voronoi.TripleLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths ShortPairs Needle Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ}
variable {d n b h k : ℕ} {J K η δ H G c A ε : ℝ}
variable {p : Plot.Parameters (some d)}

def Covers (p : Plot.Parameters (some d)) (o : Batch.Zone) :=
  ∀ u, Rate .height 1 u → ∃ v, Rate .height 1 v ∧ ∀ h, Batch.Goal p o h (u h) (v h)

theorem enough (x : Covers p .low) (y : Covers p .middle) (z : Covers p .stable) :
    GateLists.Enough p := by
  intro u a
  obtain ⟨_,r,f⟩ := x _ a
  obtain ⟨_,l,g⟩ := y _ a
  obtain ⟨_,t,h⟩ := z _ a
  obtain ⟨_,s,b⟩ := ShortRows.samples (some d) (by norm_num [Batch.margin] : 1 ≤ Batch.margin)
  exact ⟨_,((Rate.const 3).mul s).add (r.add (l.add t)),
    fun j => Batch.cut (Batch.division (f j) (g j) (h j)) (by norm_num [Batch.margin]) b⟩

theorem sufficient (d : ℕ) (g : ∀ p : Plot.Parameters (some d), Brace.Tools p →
    Rate .height 0 p.angles.labels → Covers p .low ∧ Covers p .middle ∧ Covers p .stable) :
    Guard.Bound (χ:=some d) Needle.Three (Rate .height 1) := by
  obtain ⟨δ,H,G,w,v⟩ := StationRows.setup
  obtain ⟨b,k,cfg⟩ := v d
  obtain ⟨P,pz⟩ := Current.angles_for .height (some d)
  obtain ⟨p,rfl,pc,t⟩ := prepare P w
  obtain ⟨x,y,z⟩ := g p t pz
  exact last cfg pc (enough x y z)

end
end Voronoi.TripleLists
