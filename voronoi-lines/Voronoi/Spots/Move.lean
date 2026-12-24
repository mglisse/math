import Voronoi.Spots.Order
import Voronoi.Rings.Moving
import Voronoi.Anchors.Passage
import Voronoi.Lanes.Scan

/-!
# A repeated edge with separated intervals satisfies the moving pairs test
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors
open Tickets
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {I J : Finset (Finset S.label)} {A : Finset R3} {ε : ℝ} {M : Motion χ}
variable {F B k n h D r : ℕ} {a : Trio (Finset S.label) S.label}
variable {e : Finset S.label → S.label × S.label}


theorem moving (M : Motion χ) (l : Layout A I (feet S) ε F)
    (sub : ∀ i ∈ I, feet S i ⊆ A)
    (hit : ∀ i ∈ I, S.Hit i (e i).1 (e i).2) :
    Lanes.Test I l.left l.right e (fun _ => ()) (length F M.need)
      (density (M.price M.need (levels S.n))) := by
  intro E a m edge _ u v
  rcases E.eq_empty_or_nonempty with z|ne
  · exact Horizon.empty z _
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr ne
  obtain ⟨O,d,g⟩ := l.annuli sub a m u v
  apply Horizon.pay
  refine Copies.Price.sparse (M.cover (S:=S.inUnits O one_pos)
    (F:=Horizon.edges E) (levels S.n) (a:=d.lo) (z:=d.hi) le_rfl
    (fun t => (d.lo_pos t).le) d.valid ?_ ?_) S.rank_size
  · intro t j p
    linarith only [d.lo_pos t,d.valid t,d.gaps p]
  intro x y he t
  obtain ⟨j,s⟩ := g t
  let z : ↥E := ⟨(x,y),he⟩
  have hz := hit _ (m j z)
  rw [edge j z] at hz
  refine ⟨_,⟨hz.mem,hz.left,hz.right,hz.ne⟩,?_⟩
  intro h hm
  rw [Set.mem_Icc,Sample.shift]
  exact s z _ (mem_feet (S:=S) (hz.mem_of hm))

end
end Voronoi.Spots
