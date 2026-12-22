import Voronoi.Kinetic.Read

/-!
# Many Euclidean Delaunay flips under affine planar motions

Every change of strict minimum of full cubics induces a separate
transverse empty cocircularity for each neighboring pair of fixed sites.
All selected times, even on different rows, are distinct.
-/

namespace Voronoi
open Kinetic Filter
open scoped Topology

theorem cubics_to_flips {n r : ℕ} (P : Fin n → Polynomial ℝ)
    (degree : ∀ i, (P i).natDegree ≤ 3) (z : Fin (r+1) → ℝ) (increasing : StrictMono z)
    (w : Fin (r+1) → Fin n) (change : ∀ i : Fin r, w i.castSucc ≠ w i.succ)
    (wins : ∀ i j, j ≠ w i → (P (w i)).eval (z i) < (P j).eval (z i)) (m : ℕ) :
    ∃ (a b : Fin (n+m+1) → EuclideanSpace ℝ (Fin 2)) (T : Finset ℝ),
      T.card = m*r ∧ ∀ t ∈ T, Flip (fun i s => a i + s • b i) t := by
  have E : Winners P z w := ⟨degree,wins⟩
  obtain ⟨L,h,g⟩ := E.perturb Finset.univ
  obtain ⟨ε,d,e⟩ := (eventually_mem_nhdsWithin.and
    ((h.many g increasing change m).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0)))).exists
  exact e.draw d increasing (Fintype.card_fin _)

end Voronoi
