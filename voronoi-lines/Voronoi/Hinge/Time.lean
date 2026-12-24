import Voronoi.Tripod.Bound
import Voronoi.Spacing.Core

/-!
# Local control from one shared line at either endpoint
-/

namespace Voronoi.Hinge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure

def time (f : Model S p) (b : Frame R3) (i : Finset S.label) :=
  Steering.coord b (pole f false i)

theorem step (b : Frame R3) (f : Model S p) (i j) :
    dist (time f b i) (time f b j) ≤ delta f false i j := by
  rw [Real.dist_eq]
  exact Steering.step_le ..

theorem actual (hx : x ∈ i) (mi : i ∈ S.M) (f : Model S p) (b : Frame R3) (z : Zone) :
    dist (Steering.coord b (normal S i x)) (time f b i) ≤ Pointer.width f z i := by
  rw [Real.dist_eq]
  exact (Steering.step_le ..).trans ((dist_eq_norm ..).symm.le.trans (Tripod.normal_width f mi hx z))

theorem common (u : Stations.Caps S b) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (hi : x ∈ i) (hj : x ∈ j) (f : Model S p) (z : Zone) :
    delta f false i j ≤ 4*(dist (time f b i) (time f b j) +
      Pointer.width f z i + Pointer.width f z j) := by
  have t := (Stations.normal_along u mi hi mj hj).signed
  rw [inner_sub_left,←dist_eq_norm,←Real.dist_eq] at t
  change 99*dist _ _ ≤ 100*dist (Steering.coord b (normal S i x))
    (Steering.coord b (normal S j x)) at t
  rw [delta,←dist_eq_norm]
  linarith only [t,actual hi mi f b z,actual hj mj f b z,
    dist_triangle (Steering.coord b (normal S i x)) (time f b i) (Steering.coord b (normal S j x)),
    dist_triangle_right (time f b i) (Steering.coord b (normal S j x)) (time f b j),
    Tripod.normal_width f mi hi z,Tripod.normal_width f mj hj z,
    dist_triangle_left (pole f false i) (pole f false j) (normal S i x),
    dist_triangle (normal S i x) (normal S j x) (pole f false j),
    dist_nonneg (x:=time f b i) (y:=time f b j),width_pos f mi z,width_pos f mj z]

end
end Voronoi.Hinge
