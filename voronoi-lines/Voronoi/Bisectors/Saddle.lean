import Voronoi.Bisectors.Chart

/-!
# Every strong competitor imposes an interval on this ruling
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

theorem along (g : Data a b O f s d r) (p : r ≠ 0) (h : a.score X = b.score X)
    (u : a.score (X+V) = b.score (X+V)) (v : inner ℝ V f.N = 0) :
    ∃ t : ℝ, V = t • (saddle f O (rate s d) r).velocity (uCoord f O X) := by
  let C := saddle f O (rate s d) r
  let z := vCoord f O X
  let w := vCoord f O (X+V)
  have e : C.point (uCoord f O X) w = X+V := by
    have q := recover g p u
    rw [unchanged v] at q
    exact q
  rw [C.offset _ z w] at e
  have r : C.point (uCoord f O X) z = X := recover g p h
  rw [r] at e
  exact ⟨w-z,(add_left_cancel e).symm⟩

theorem saddle_on (g : Data a b O f s d r) (p : r ≠ 0) (h : a.score X = b.score X) :
    On a b (saddle f O (rate s d) r) X := by
  refine ⟨_,_,recover g p h,?_⟩
  obtain ⟨V,u,v,e⟩ := corrected g h
  obtain ⟨t,tv⟩ := along g p h u v
  intro k y
  have o := y.compare e
  rw [tv] at o
  exact scaled o

theorem saddle_cover (g : Data a b O f s d r) (p : r ≠ 0) : Cover a b := by
  let C := saddle f O (rate s d) r
  refine ⟨{C},by simp,?_,fun X h => ⟨C,mem_singleton_self _,saddle_on g p h⟩⟩
  intro B m
  rw [mem_singleton.mp m]
  exact saddle_chart g p

end
end Voronoi.Bisectors
