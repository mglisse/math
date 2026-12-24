import Voronoi.Axial.Arrow

/-!
# The middle label bounds the height for arbitrary station lengths
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set

/-- Both comparisons with the losing middle label start strict.
The other center only needs to win weakly against the two outside labels. -/
theorem middle_height (h : Pose f c θ r θ y η)
    (ca : Arrow f c a θ η) (bc : Arrow f b c θ η)
    (pa : ‖a.p‖ ≤ tol*r*θ) (pb : ‖b.p‖ ≤ tol*r*θ)
    (la : c.score (r • f.V θ y) < a.score (r • f.V θ y))
    (lb : c.score (r • f.V θ y) < b.score (r • f.V θ y))
    (R W : ℝ → ℝ)
    (contR : ContinuousOn R (Icc (θ/2) (2*θ)))
    (contW : ContinuousOn W (Icc (θ/2) (2*θ)))
    (sel : ∀ t ∈ Icc (θ/2) (2*θ), 4*r ≤ R t → Pose f c θ (R t) t (W t) η)
    (wins : ∀ t ∈ Icc (θ/2) (2*θ),
      let Y := R t • f.V t (W t)
      a.score Y ≤ c.score Y ∧ b.score Y ≤ c.score Y) :
    ∃ t ∈ Icc (θ/2) (2*θ), R t < 4*r := by
  by_contra! large
  let Y := fun t => R t • f.V t (W t)
  have hc : ContinuousOn Y (Icc (θ/2) (2*θ)) := by unfold Y Frame.V; fun_prop
  obtain ⟨t,ht,k,hk,same⟩ := h.aim.match_normal h.axis R Y hc (fun t ht => (sel t ht (large t ht)).aim) large
  have g := sel t ht (large t ht)
  have wo := wins t ht
  apply hk.not_gt
  apply a.middle_shorter c b la lb wo.1 wo.2 same
  · intro s hs
    have hu := Icc_subset_uIcc hs
    rw [uIcc_comm] at hu
    exact ca.segment h g (large t ht) hu h.off pa
  · intro s hs
    exact bc.segment h g (large t ht) (Icc_subset_uIcc hs) pb h.off

end
end Voronoi.Axial
