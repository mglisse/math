import Voronoi.Bisectors.Saddle

/-!
# The two planes in the intersecting case
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

def plane (O U V : R3) : Sheet := ⟨O,U,V,0⟩

theorem plane_n (f : Frame R3) (O : R3) (t z : ℝ) :
    (plane O f.N f.e).point t z = point f O t 0 z := by
  simp [plane,Sheet.point,Sheet.velocity,point,add_assoc]

theorem plane_t (f : Frame R3) (O : R3) (t z : ℝ) :
    (plane O f.T f.e).point t z = point f O 0 t z := by
  simp [plane,Sheet.point,Sheet.velocity,point,add_assoc]

theorem first_plane (g : Data a b O f s d 0) : Chart a b (plane O f.N f.e) := by
  constructor
  · intro t z
    rw [g.equation,plane_n,coordinate_v,mul_zero,zero_mul,add_zero]
  · intro t z u v eq
    rw [plane_n,plane_n] at eq
    exact ⟨by simpa only [coordinate_u] using congrArg (uCoord f O) eq,
      by simpa only [coordinate_w] using congrArg (wCoord f O) eq⟩

theorem second_plane (g : Data a b O f s d 0) : Chart a b (plane O f.T f.e) := by
  constructor
  · intro t z
    rw [g.equation,plane_t,coordinate_u,mul_zero,zero_mul,zero_mul,add_zero]
  · intro t z u v eq
    rw [plane_t,plane_t] at eq
    exact ⟨by simpa only [coordinate_v] using congrArg (vCoord f O) eq,
      by simpa only [coordinate_w] using congrArg (wCoord f O) eq⟩

theorem all_sites (g : Data a b O f s d 0) (U : R3) (k : Site R3) (t : ℝ) :
    Retained ⟨plane O U f.e,a,k⟩ t := by
  simp only [Retained,plane,Sheet.velocity,smul_zero,add_zero,Site.station,g.normal]
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem planes_cover (g : Data a b O f s d 0) : Cover a b := by
  let A := plane O f.N f.e
  let B := plane O f.T f.e
  refine ⟨{A,B},(card_insert_le _ _).trans (by simp),?_,?_⟩
  · intro C m
    rcases mem_insert.mp m with rfl|e
    · exact first_plane g
    · rw [mem_singleton.mp e]
      exact second_plane g
  intro X e
  have x := (g.equation _).mp e
  rw [zero_mul,zero_add] at x
  have d0 := g.live.resolve_right (not_not.mpr rfl)
  have m : rate s d ≠ 0 := div_ne_zero (mul_ne_zero g.positive.ne' d0) (by norm_num)
  rcases mul_eq_zero.mp x with l|l
  · have j := (mul_eq_zero.mp l).resolve_left m
    exact ⟨B,by simp,vCoord f O X,wCoord f O X,by rw [plane_t,← j,read],fun k _ => all_sites g _ k _⟩
  · exact ⟨A,by simp,uCoord f O X,wCoord f O X,by rw [plane_n,← l,read],fun k _ => all_sites g _ k _⟩

end
end Voronoi.Bisectors
