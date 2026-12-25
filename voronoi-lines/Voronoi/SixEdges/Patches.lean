import Voronoi.SixEdges.Exposure
import Voronoi.ContactOrder.Words

/-!
# A single chart for all six pairs in a patch
-/

namespace Voronoi.SixEdges

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section


open ContactOrder Endpoint Timeline Local
variable {d n m b L : ℕ} {S : Sample R3 (some d)} {R K ε δ η : ℝ} {B : Scale R3}
variable {H : Finset (Edge S)} {P : ListData S b K} {e : Edge S}

theorem patch (u : Patch P H L η B δ) (m : e ∈ H)
    (close : ∀ w ∈ H, ∀ k j, ‖Patch.dir P B w k-Patch.dir P B e j‖ ≤ δ)
    (test : SixEdges.Test R3 0 n (10000+1) (2000*δ)) (many : Exposure.charge 0 n d < b)
    (G : TestGraph S 0) (h : ∀ z, projectedPairs H (G.x z) (G.y z)) :
    Blocks G := by
  let k := (⟨0,u.many⟩ : Fin b)
  obtain ⟨g,gn,a⟩ := u.perpendicular m k
  have near (w) (m' : w ∈ H) (j) : ‖Patch.dir P B w j-g.T‖ ≤ 601*δ := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub
      (Patch.dir P B w j) (Patch.dir P B e k) g.T,close w m' j k,a]
  have pos : 0 < 1000*δ := mul_pos (by norm_num) u.posδ
  obtain ⟨Y,r₀,good⟩ := Exposure.realize
    (Exposure.room S B (S.Y B (P.base e)) pos (rings P B u.posK))
  have left : ∀ i, ∃ w ∈ H, G.i i = site w false := by
    intro i
    obtain ⟨r,rfl⟩ := G.usedL i
    obtain ⟨w,z,x,_⟩ := projected_mem (h r)
    exact ⟨w,z,x.symm⟩
  have right : ∀ i, ∃ w ∈ H, G.j i = site w true := by
    intro i
    obtain ⟨r,rfl⟩ := G.usedR i
    obtain ⟨w,z,_,x⟩ := projected_mem (h r)
    exact ⟨w,z,x.symm⟩
  have l := u.anchors m false (l:=G.i) left
  have r := u.anchors m true (l:=G.j) right
  rw [← gn] at l r
  have f : 0 < ‖Patch.axis P B e‖ := lt_of_lt_of_le (by norm_num) (u.full_chord m)
  exact exposed (u.trail m g.normT near G h) pos (by linarith) good r₀ (by norm_num) test l r
    ((by norm_num : (1:ℝ)/10000 ≤ 1/1).trans (u.full_chord m))
    (gn.symm ▸ Frame.dir_eq f) many

end
end Voronoi.SixEdges
