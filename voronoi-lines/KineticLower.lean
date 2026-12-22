import Lower
import Voronoi.Kinetic

/-!
# Superquadratic Euclidean Delaunay flips

Run bash check-lower.sh --kinetic for the pinned cubic construction.
The selected empty cocircularities are all transverse.
-/

namespace Voronoi
open Lower Kinetic

theorem kinetic_delaunay_lower :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (a b : Fin n → EuclideanSpace ℝ (Fin 2)) (T : Finset ℝ),
      n^2*inverseAckermann n ≤ 30*T.card ∧
        ∀ t ∈ T, Flip (fun i s => a i + s • b i) t := by
  obtain ⟨k,h⟩ := words
  refine ⟨k,fun n e => ?_⟩
  obtain ⟨a,m,r,eq,⟨P,z,w,_,_,inc,diff,win⟩,q⟩ := h n e
  have cmp (i) (j) (d : j ≠ w i) :
      (poly (P (w i))).eval (z i) < (poly (P j)).eval (z i) := by
    rw [poly_eval,poly_eval]
    exact win i j d
  obtain ⟨u,v,T,c,f⟩ := cubics_to_flips (r:=r+1) (fun i => poly (P i))
    (fun _ => poly_degree _) z inc w (fun j => diff j.castSucc j.succ rfl) cmp m
  subst n
  exact ⟨u,v,T,q.trans (Nat.mul_le_mul_left _ (by rw [c]; exact Nat.mul_le_mul_left _ (Nat.le_succ _))),f⟩

end Voronoi

#print axioms Voronoi.kinetic_delaunay_lower
