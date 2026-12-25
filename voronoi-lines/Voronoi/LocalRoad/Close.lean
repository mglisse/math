import Voronoi.TravelTest.Count
import Voronoi.Road.Outer

/-!
# Using the separated radii of the near annuli
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

theorem close_count (s : Scene p S T D U z₀ g) (thin : Travel.Thin S T) (hj : j ∈ S.M) {w : Annuli b₁ K}
    (wide : 10000000000000000000*Width.cut p ≤ K)
    (pk : 0 < K) (z : Fin (f₀ (levels S.n)) → Fin b₁) (mono : StrictMono z)
    (test : TravelTest.Checks χ f₀ g₀) :
    Sparse univ (fun x y => ∀ t, observation S D z₀ g j p w true (z t) x y) q (g₀ (levels S.n)) := by
  let R := radius S D z₀ g j
  let A (t : Fin (f₀ (levels S.n))) := S.M.filter fun i =>
    R i ∈ Set.Icc (w.lo (z t.rev)) (w.hi (z t.rev)) ∧ R i ≤ Width.cut p * scale S D i
  refine test q S T U _ ⟨thin,s.cap,A,?_,?_⟩
  · intro a b l i mi k mk
    obtain ⟨hi,⟨li,_⟩,ci⟩ := mem_filter.mp mi
    obtain ⟨hk,⟨lk,uk⟩,ck⟩ := mem_filter.mp mk
    have gap := s.gap hi hk ((w.lo_pos _).trans_le lk) hj wide ci
      ((mul_le_mul_of_nonneg_left uk pk.le).trans
        ((w.gaps (mono (Fin.rev_lt_rev.mpr l))).trans li))
    exact ⟨s.together hi hk ci ck gap,gap⟩
  intro x y g t
  obtain ⟨i,u,v,r⟩ := g t.rev
  exact ⟨i,mem_filter.mpr ⟨u.mem,v,of_decide_eq_true r⟩,u⟩

end
end Voronoi.LocalRoad
