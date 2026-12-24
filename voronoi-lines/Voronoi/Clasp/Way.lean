import Voronoi.Clasp.Turn

/-!
# The same sign works at both contacts for every arrival
-/

namespace Voronoi.Clasp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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

open Pitch Voyage
variable {hard hard' : Prop}

theorem way (x : Good f i (ang f c i) K) (l : 100*Kite.angle f e c j ≤ ang f c i)
    (u : Stations.Caps S b) (mj : j ∈ S.M) (a : f.R.atEnd e i = f.R.atEnd e j) :
    0 ≤ sign f b c i * Pointer.step f e b i j := by
  have t := Steering.measure (cap f x.mem e u) (later_cap mj a u)
  rw [later_pole,later_turn] at t
  change 99*delta f e i j ≤ 100*|Steering.coord b (pole f e j)-Steering.coord b (pole f e i)| at t
  refine steer (turn x l).1 t (C:=Steering.coord b c.N)
    (D:=Steering.coord b (pole f false i)) ?_ ?_ (unit f b c i) (positive_sense _)
  · exact (mul_le_mul_of_nonneg_left (Steering.step_le b (pole f e j) c.N)
      (by norm_num : (0:ℝ) ≤ 100)).trans l
  have v := (Steering.step_le b _ _).trans (swap f x.mem e)
  linarith only [v,x.low,ap f x.mem]

def Force (f : Model S p) (e : Bool) (b : Frame R3) (i : Finset S.label) (K γ : ℝ) :=
  ∃ mi : i ∈ S.M, Pointer.Strong f b e mi K γ

theorem force (mi : i ∈ S.M) :
    Force f e b i K γ ↔ Pointer.Strong f b e mi K γ :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨mi,h⟩⟩

end
end Voronoi.Clasp
