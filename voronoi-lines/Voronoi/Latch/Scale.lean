import Voronoi.Wing.Final
import Voronoi.Bracket.Lower

/-!
# The scale at the common strong endpoint
-/

namespace Voronoi.Latch

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ T K R ρ κ η J : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Ledge Endpoint Departure Pitch Timeline
variable {ι : Type} {M : ℕ} {E V : Finset (ι × ι)} {L : ι → S.label}
variable {r : Fin h → ι × ι → I} {u v w : Fin h} {l a : Fin h → ℝ}
variable {z : Setup f} {A B C D : ι × ι} {G : Fin h → S.label → ℝ}
variable {strong : Bool}
open Aperture
variable {d : Bool}
variable {v₁ v₂ v₃ : Fin h}

def scale (z : Setup f) (r : Fin h → ι × ι → I) (B D : ι × ι) (v : Fin h) :=
  10^41*min (z.size (r v B).val) (z.size (r v D).val)

variable (t : Pattern z E L r M b l a e true G A B C D)
include t

theorem close (i v : Fin h) :
    2*dist (S.Q (r i B).val (label L e B)) (point f e (r v D).val) ≤ scale z r B D v := by
  rw [←t.contact t.fork.b]
  have x := Wing.common t.toScreen t.fork.b t.fork.d t.fork.bd i v
  unfold scale
  linarith only [x,dist_nonneg (x:=point f e (r i B).val) (y:=point f e (r v D).val)]

theorem pos (v : Fin h) : 0 < scale z r B D v :=
  mul_pos (by norm_num) (lt_min (t.entry v t.fork.b).pos (t.entry v t.fork.d).pos)

theorem room (i v : Fin h) :
    100*scale z r B D v ≤ z.far (r i B).val := by
  have x := t.entry i t.fork.b
  have y := min_le_left (z.size (r v B).val) (z.size (r v D).val)
  have w := t.same t.fork.b i v
  unfold scale
  linarith only [x.space.free x.pos,x.pos,y,w]

theorem offset (v : Fin h) :
    ‖Watch.perp (S.L (label L e B)) (point f e (r v D).val)‖ ≤ scale z r B D v := by
  rw [Watch.perp,←dist_eq_norm]
  apply (Arena.closest _ _ (S.X (r v B).val)).trans
  change dist (S.Q (r v B).val (label L e B)) (point f e (r v D).val) ≤ _
  linarith only [close t v v,pos t v]

theorem base (v : Fin h) :
    (S.L (label L e C)).foot (point f e (r v D).val) = point f e (r v D).val := by
  rw [t.contact t.fork.d,show label L e C = label L e D from congrArg L t.fork.cd]
  exact Bracket.foot _ _

end
end Voronoi.Latch
