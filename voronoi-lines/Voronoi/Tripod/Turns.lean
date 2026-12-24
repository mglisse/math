import Voronoi.Tripod.Budget

/-!
# The first observation of each pair supplies a usable turn
-/

namespace Voronoi.Tripod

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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {A₀ : ℤ} {Q₁ : Finset S.label → R3} {r : Finset S.label → β₁}
variable {a : Bool → Finset S.label → Iris.Tag g}
open Departure
open Iris
variable {d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a}

theorem triangle (f : Model S p) (e : Bool) (c : Frame R3) (i j) :
    delta f e i j ≤ Kite.angle f e c i + Kite.angle f e c j := by
  simp only [delta,Kite.angle,←dist_eq_norm]
  exact dist_triangle_right ..

theorem triangle' (f : Model S p) (e : Bool) (c : Frame R3) (i j) :
    Kite.angle f e c i ≤ delta f e i j + Kite.angle f e c j := by
  simp only [delta,Kite.angle,←dist_eq_norm]
  exact dist_triangle ..

theorem change (f : Model S p) (mi : i ∈ S.M) (e : Bool) (c : Frame R3) :
    Kite.angle f e c i ≤ theta f i + Kite.angle f false c i := by
  unfold Kite.angle
  rw [←dist_eq_norm,←dist_eq_norm]
  exact (dist_triangle _ (pole f false i) _).trans
    (add_le_add_left (normal_width f mi (f.roles.long mi e).left .stable) _)

structure Turn (s : Scene f) (c : Frame R3) (e : Bool) (i j : Finset S.label) : Prop where
  low : 10^59*theta f j ≤ Kite.angle f e c i
  high : Kite.angle f e c i ≤ 10^42*theta f i
  space : 10^7*Rim.size s i ≤ accuracy*(S.r i*Kite.angle f e c i)

theorem Turn.pos (t : Turn s c e i j) (mj : j ∈ S.M) : 0 < Kite.angle f e c i :=
  lt_of_lt_of_le (mul_pos (by norm_num) (tp f mj)) t.low

theorem Turn.ready (t : Turn s c e i j) (mi : i ∈ S.M) :
    Rail.Stable f i (Kite.angle f e c i) :=
  Tripod.stable mi t.space (by linarith only [t.high,tp f mi])

theorem turn (d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a) (g₀ : Tools p)
    (mi : i ∈ I) (mj : j ∈ I) (w : f.R.long e i = f.R.long e j)
    (z : s.coarse i = s.coarse j) (t : time I f i < time I f j)
    (ai : Kite.angle f e c i ≤ 10^42*theta f i)
    (aj : Kite.angle f e c j ≤ 10^42*theta f j) : Turn s c e i j := by
  have pi := d₀.mem mi
  have pj := d₀.mem mj
  have h := tp f pj
  have y := triangle f e c i j
  have x : 10^60*theta f j < delta f e i j := by
    rcases d₀.spread mi mj w z t with v|v
    · exact v
    linarith only [v,d₀.grid.next mi mj t,h]
  have low : 10^59*theta f j ≤ Kite.angle f e c i := by linarith only [x,y,aj,h]
  refine ⟨low,ai,?_⟩
  by_cases u : 10^10*delta f e i j ≤ theta f i + theta f j
  · have l := cross g₀.space (Encounter.calm pi pj w u) z .stable
    exact Tripod.scale s pi l (by change theta f j ≤ _; linarith only [low,h])
  apply own s g₀ pi .stable
  change theta f i ≤ _
  linarith only [not_le.mp u,low,y,aj,h]

end
end Voronoi.Tripod
