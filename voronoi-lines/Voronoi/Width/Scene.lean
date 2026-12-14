import Voronoi.Width.Thick
import Voronoi.Exponent.TallBand

/-!
# Marking a normal by the ratio of diameter to radius
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {χ : Option ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k n m b l : ℕ} {S : Sample E χ} {N : E}
variable {p : Polar.Test E q χ} {H K D : ℝ} {i j : Finset S.label}
variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

def normalized (S : Sample E χ) := ∀ i ∈ S.M, S.d i ∈ Set.Icc (1:ℝ) 2

def width (S : Sample E χ) (i : Finset S.label) := S.d i / S.r i

theorem positive (hi : i ∈ S.M) : 0 < width S i :=
  div_pos (S.positive_d i hi) (S.positive_r i hi)

def V (S : Sample E χ) (X : Finset S.label → E) (g : Finset S.label → Finset S.label) :=
  radial X (width S) ∘ g

def cut (p : Polar.Test E q χ) := 4*p.width
def margin (p : Polar.Test E q χ) := cut p + 10
def radius (p : Polar.Test E q χ) := 2*margin p + 403

theorem pos_cut (p : Polar.Test E q χ) : 400 ≤ cut p := by
  unfold cut
  linarith only [p.large_width]

theorem big (p : Polar.Test E q χ) : 201 ≤ radius p := by
  unfold radius margin
  linarith only [pos_cut p]

structure Scene (p : Polar.Test E q χ) (H : ℝ) (S : Sample E χ)
    (X : Finset S.label → E) (g : Finset S.label → Finset S.label) : Prop where
  band : normalized S
  base : Normals.Chart p H S X
  slim : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖X i-X j‖ < p.δ/8
  net : Grouping.Class S.M (radial X (width S)) (width S) g
  cap : 8*radius p ≤ H

namespace Scene
variable (s : Scene p H S X g)
include s

theorem edge (hi : i ∈ S.M) {y : S.label} (hy : y ∈ i) :
    dist ((S.L y).normal (S.X i) (S.r i)) (X i) ≤ width S i := by
  obtain ⟨z,hz,t⟩ := s.base.head i hi
  rw [t,Site.spread _ _ _ (S.positive_r i hi)]
  exact div_le_div_of_nonneg_right ((S.s.mark _ hi).spread _ hy _ hz) (S.positive_r i hi).le

theorem ratio (hi : i ∈ S.M) (hj : j ∈ S.M)
    (lt : 0 < dist (V S X g i) (V S X g j)) :
    width S i ≤ 4*dist (V S X g i) (V S X g j) ∧
    width S j ≤ 4*dist (V S X g i) (V S X g j) :=
  widths s.net hi hj rfl lt

theorem cluster (hi : i ∈ S.M) (hj : j ∈ S.M)
    (low : dist (V S X g i) (V S X g j) ≤ cut p * width S i) :
    dist (X i) (X (g j)) ≤ 2*margin p * width S i := by
  let t := dist (V S X g i) (V S X g j)
  have t' : width S (g j) ≤ width S (g i)+t :=
    (radial_spacing s.base.unit (fun _ h => positive h)).lip _ (s.net.mem _ hj) _
      (s.net.mem _ hi) |>.trans_eq (by rw [dist_comm]; rfl)
  have a : dist (X i) (V S X g i) ≤ 3*width S i :=
    held s.net s.base.unit (fun _ h => positive h) hi
  have c := dist_triangle (X i) (V S X g i) (V S X g j)
  have b := dist_triangle_right (X i) (X (g j)) (V S X g j)
  have devj : dist (X (g j)) (V S X g j) = width S (g j) :=
    dev (s.base.unit _ (s.net.mem _ hj)) (positive (s.net.mem _ hj))
  unfold margin
  dsimp [t] at t'
  linarith only [c,t',a,b,devj,s.net.minimal i hi,low,positive hi]

end Scene

end
end Voronoi.Width
