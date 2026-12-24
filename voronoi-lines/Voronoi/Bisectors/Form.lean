import Voronoi.Bisectors.Data

/-!
# Factoring the score difference in the two bisector coordinates
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

theorem difference (a b : Site R3) (O V : R3) :
    a.score (O+V)-b.score (O+V) = a.score O-b.score O +
      inner ℝ (a.foot O-b.foot O) V +
      inner ℝ (a.u+b.u) V * inner ℝ (a.u-b.u) V / 2 := by
  have x := expand_score a O V 1
  have y := expand_score b O V 1
  simp only [one_smul,one_mul,one_pow,Site.station] at x y
  rw [x,y,inner_sub_left,inner_add_left,inner_sub_left]
  ring

def uCoord (f : Frame R3) (O X : R3) := inner ℝ (X-O) f.N
def vCoord (f : Frame R3) (O X : R3) := inner ℝ (X-O) f.T
def wCoord (f : Frame R3) (O X : R3) := inner ℝ (X-O) f.e

def rate (s d : ℝ) := s*d/2

theorem Data.equation (g : Data a b O f s d r) (Y : R3) :
    a.score Y = b.score Y ↔
      r*wCoord f O Y + rate s d*uCoord f O Y*vCoord f O Y = 0 := by
  have e := difference a b O (Y-O)
  rw [add_sub_cancel,g.tie,sub_self,zero_add,g.plus,g.minus,g.chord] at e
  simp only [real_inner_smul_right,real_inner_comm (Y-O)] at e
  rw [← sub_eq_zero,e]
  unfold wCoord uCoord vCoord rate
  ring_nf

theorem Data.slip (g : Data a b O f s d r) (p : a.score X = b.score X)
    (u : inner ℝ V f.N = 0) (v : inner ℝ (a.foot X-b.foot X) V = 0) :
    a.score (X+V) = b.score (X+V) := by
  rw [← sub_eq_zero,difference,p,v,g.plus,real_inner_smul_left,real_inner_comm V f.N,u]
  ring

end
end Voronoi.Bisectors
