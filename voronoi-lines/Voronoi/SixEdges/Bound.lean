import Voronoi.SixEdges.Patches

/-!
# At most two spokes continue from a common right end
-/

namespace Voronoi.SixEdges

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section


open ContactOrder Endpoint Timeline Local
variable {d n m b L : ℕ} {S : Sample R3 (some d)} {R K ε δ η : ℝ} {B : Scale R3}
variable {H : Finset (Edge S)} {P : ListData S b K} {e : Edge S}

/-- No common coordinates across the rest of the graph are needed. -/
theorem ends (u : Patch P H L η B δ) (m : e ∈ H) (size : H.card ≤ 6) (p : roles H)
    (close : ∀ w ∈ H, ∀ k j, ‖Patch.dir P B w k-Patch.dir P B e j‖ ≤ δ)
    (test : SixEdges.Test R3 0 n (10000+1) (2000*δ)) (many : Exposure.charge 0 n d < b) :
    Ends (projectedPairs H) := by
  let V := H.image labels
  have cap : V.card ≤ 9*0+6 := card_image_le.trans size
  have nz : V.Nonempty := ⟨_,mem_image_of_mem labels m⟩
  obtain ⟨G,sub,all⟩ := TestGraph.make (projected_roles p u.toValid m)
    V nz cap (fun _ h => h)
  refine fun y U hits => (patch u m close test many G sub).ends y U ?_
  intro x h
  obtain ⟨l,z,r,t⟩ := hits x h
  exact ⟨all (x,y) l,z,all (x,z) r,t⟩

end
end Voronoi.SixEdges
