import Voronoi.Pitch.Bounds

/-!
# Measuring the same turn at either short contact
-/

namespace Voronoi.Pitch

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

abbrev ang (f : Model S p) (c : Frame R3) := Kite.angle f false c

theorem swap (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    ‖pole f e i-pole f false i‖ ≤ angle f i := by
  cases e
  · rw [sub_self,norm_zero]
    exact (ap f mi).le
  exact (Pointer.other f mi true).le

theorem away (x : Good f i (ang f c i) K) (e : Bool) :
    ang f c i ≤ Kite.angle f e c i + angle f i ∧
    Kite.angle f e c i ≤ ang f c i + angle f i := by
  have t := norm_sub_le_norm_sub_add_norm_sub (pole f false i) (pole f e i) c.N
  have v := norm_sub_le_norm_sub_add_norm_sub (pole f e i) (pole f false i) c.N
  rw [norm_sub_rev (pole f false i) (pole f e i)] at t
  unfold ang Kite.angle
  constructor <;> linarith only [t,v,swap f x.mem e]

theorem turns (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (g : 10^4*ang f c i ≤ ang f c j) (e : Bool) :
    ang f c j ≤ 2*delta f e i j ∧ delta f e i j ≤ 2*ang f c j := by
  have u := Tripod.triangle' f e c j i
  rw [Dial.flip] at u
  constructor
  · linarith only [u,(away x e).2,(away y e).1,x.low,y.low,g,x.pos]
  linarith only [Tripod.triangle f e c i j,(away x e).2,(away y e).2,x.low,y.low,g,x.pos]

theorem gap {ι : Type} {E : Finset ι} {d : Fin n → ι → ℝ} {a c : ι} {t u : Fin n}
    (x : Vane.Table E d) (l : t < u) (ha : a ∈ E) (hc : c ∈ E) :
    10^9*d t a ≤ d u c :=
  (mul_le_mul_of_nonneg_right Vane.large (x.pos t a ha).le).trans (x.gap l _ ha _ hc)

end
end Voronoi.Pitch
