import Voronoi.BoxAngles.Ray

/-!
# The two observations of a far turn
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

theorem Move.sight (w : Move S i j x y c)
    (g : NearAxes.Fine p c) (s : Resolves S i j x y O c)
    (n : ‖normal S i x-f.N‖ ≤ c*turn S i j x)
    (t : ‖heading S i j x-f.T‖ ≤ 2*c)
    (lo : A ≤ turn S i j x/8) (hi : 8*turn S i j x ≤ C) :
    Sectors.Sight (here S O) p f A C j x y := by
  refine translated (w.ray s n t) (inv_pos.mpr (S.positive_r _ w.hit.mem)) g w.hit ?_ lo hi
  intro u e
  linarith only [s u e,mul_pos g.pos w.pos]

theorem Move.two (w : Move S i j x y c)
    (g : NearAxes.Fine p c) (a : Resolves S i j x y O c)
    (b : Resolves S i j x y (S.Q i x) c)
    (n : ‖normal S i x-normal S l u‖ ≤ c*turn S i j x)
    (eq : f.N = normal S l u)
    (t : ‖heading S i j x-f.T‖ ≤ 2*c)
    (lo : A ≤ turn S i j x/8) (hi : 8*turn S i j x ≤ C) :
    Sectors.Sight (here S O) p f A C j x y ∧
    Sectors.Sight (here S (S.Q i x)) p f A C j x y := by
  rw [← eq] at n
  exact ⟨w.sight g a n t lo hi,w.sight g b n t lo hi⟩

end
end Voronoi.BoxAngles
