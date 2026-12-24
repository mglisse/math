import Voronoi.Hinge.Time

/-!
# Scalar distances and angular distances from a central observation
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

def Apart (f : Model S p) (zone : Zone) (b : Frame R3) (i j : Finset S.label) :=
  Ahead f zone b i j ∨ Ahead f zone b j i

theorem upper (a : Ahead f zone b i j) (u : Placed f zone b i (stamp f zone b i))
    (p : 0 < Pointer.width f zone i) :
    time f b i < stamp f zone b j := by
  unfold time
  unfold Ahead at a
  linarith only [a,(u false).2,p]

theorem drift (a : Ahead f zone b i j) (u : Placed f zone b i (stamp f zone b i))
    (v : Placed f zone b j (stamp f zone b j))
    (p : 0 < Pointer.width f zone i) (e e' : Bool) :
    Pointer.width f zone i + Pointer.width f zone j ≤
      Steering.coord b (pole f e' j)-Steering.coord b (pole f e i) := by
  unfold Ahead at a
  linarith only [a,(u e).2,(v e').1,p]

theorem Apart.widths (a : Apart f zone b i j) (d : Clock s I zone b ε K₀ n)
    (mi : i ∈ I) (mj : j ∈ I) (e e' : Bool) :
    Pointer.width f zone i + Pointer.width f zone j ≤
      dist (Steering.coord b (pole f e i)) (Steering.coord b (pole f e' j)) := by
  rcases a with h|h
  · rw [dist_comm,Real.dist_eq]
    exact (drift h (d.window mi) (d.window mj) (width_pos f (d.mem mi) _) e e').trans
      (le_abs_self _)
  rw [Real.dist_eq,add_comm]
  exact (drift h (d.window mj) (d.window mi) (width_pos f (d.mem mj) _) e' e).trans
    (le_abs_self _)

theorem Apart.lower (a : Apart f zone b i j) (d : Clock s I zone b ε K₀ n)
    (mi : i ∈ I) (mj : j ∈ I) (z : Tripod.Focus f c j) (e) :
    Pointer.width f zone i ≤ Kite.angle f e c i ∧
    dist (time f b i) (time f b j) ≤ 2*Kite.angle f e c i := by
  let U := Steering.coord b (pole f e i)
  have r : Pointer.width f zone i + Pointer.width f zone j ≤ dist U (time f b j) :=
    a.widths d mi mj e false
  have t : dist U (time f b j) ≤ Kite.angle f e c i := by
    rw [Kite.angle,z.pole_eq,Real.dist_eq]
    exact Steering.step_le ..
  have x : dist U (time f b i) ≤ Pointer.width f zone i :=
    actual (f.roles.long (d.mem mi) e).left (d.mem mi) f b zone
  constructor <;> linarith only [r,x,t,width_pos f (d.mem mj) zone,
    dist_triangle_left (time f b i) (time f b j) U]

theorem Apart.near (a : Apart f zone b i j) (d : Clock s I zone b ε K₀ n)
    (mi : i ∈ I) (mj : j ∈ I) (hi : x ∈ i) (hj : x ∈ j) :
    delta f false i j ≤ 8*dist (time f b i) (time f b j) := by
  have w : Pointer.width f zone i + Pointer.width f zone j ≤ dist (time f b i) (time f b j) :=
    a.widths d mi mj false false
  linarith only [w,common d.aim.caps (d.mem mi) (d.mem mj) hi hj f zone]

end
end Voronoi.Hinge
