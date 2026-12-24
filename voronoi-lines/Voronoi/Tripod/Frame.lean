import Voronoi.Tripod.Room

/-!
# Using a contact of the last observations as the common pole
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

structure Focus (f : Model S p) (c : Frame R3) (i : Finset S.label) : Prop where
  mem : i ∈ S.M
  pole_eq : c.N = pole f false i
  line : c.e = (site f false i).u

theorem focus (f : Model S p) (m : k ∈ S.M) : ∃ c, Focus f c k := by
  obtain ⟨c,u,v⟩ := Vane.build (pole f false k) (site f false k).u
    (norm_normal m (f.chord m).hit.left) (site f false k).unit (normal_orth ..)
  exact ⟨c,m,u,v⟩

theorem normal_width (f : Model S p) (m : i ∈ S.M) (mx : x ∈ i) (z : Zone) :
    dist (normal S i x) (pole f false i) ≤ Pointer.width f z i := by
  apply le_trans _ (width_le f m z)
  rw [Pointer.width,le_div_iff₀ (S.positive_r _ m),mul_comm,dist_eq_norm,pole,
    same_station m,← dist_eq_norm]
  exact ((S.s.mark _ m).spread _ (f.chord m).hit.left _ mx).trans
    (by linarith only [enlarge f (by decide : Zone.middle ≠ .stable) m,S.positive_d _ m])

namespace Focus
variable (focus₀ : Focus f c k)
include focus₀

theorem small (mi : i ∈ S.M) (e) : Kite.angle f e c i ≤ 1/10000 := by
  have h := f.group.cap
  unfold Kite.angle
  rw [focus₀.pole_eq]
  have z := h _ mi _ (f.roles.long mi e).left _ focus₀.mem _ (f.chord focus₀.mem).hit.left
  exact z.trans (by linarith only [p.units.narrow])

theorem tilt (g : Tools p) (mi : i ∈ S.M) (mx : x ∈ i) (z : Zone)
    (a : 100*(Pointer.width f z i + Kite.angle f false c i) ≤ accuracy*α) :
    Vane.Tilt c (S.L x) α := by
  refine ⟨?_,?_⟩
  · rw [focus₀.line]
    exact (f.group.dir _ mi _ mx _ focus₀.mem _ (f.chord focus₀.mem).hit.left).trans g.narrow
  have t := abs_real_inner_le_norm (S.L x).u (normal S i x - c.N)
  rw [inner_sub_right,normal_orth,zero_sub,abs_neg,(S.L x).unit,one_mul,←dist_eq_norm] at t
  rw [Kite.angle,←dist_eq_norm] at a
  linarith only [a,t,normal_width f mi mx z,dist_triangle (normal S i x) (pole f false i) c.N]

end Focus

end
end Voronoi.Tripod
