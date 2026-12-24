import Voronoi.Pitch.Scalar

/-!
# Stable readings and the angular allowance
-/

namespace Voronoi.Pitch

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {y z : S.label}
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

structure Fixed (f : Model S p) (i : Finset S.label) (α : ℝ) : Prop extends Rail.Stable f i α where
  mem : i ∈ S.M
  here : Uses f .stable i

namespace Fixed
variable (x : Fixed f i α)
include x

theorem pos : 0 < α :=
  (mul_pos (by norm_num) (ap f x.mem)).trans_le x.low

theorem stable : 100*f.sigma i*α ≤ angle f i := by
  have t := (Pointer.stable x.mem x.here x.low x.top false).fixed
  rw [partner,Pointer.ratio] at t
  exact t

theorem identity : slope f i α*(2*α) = angle f i :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) x.pos).ne'

theorem good : Good f i α (slope f i α) := by
  refine ⟨x.mem,Pointer.big x.mem x.here (by decide),x.low,?_,?_,?_,?_⟩
  · linarith only [x.top,tp f x.mem]
  · linarith only [x.stable,ap f x.mem]
  · linarith only [x.identity,ap f x.mem]
  apply le_of_mul_le_mul_right _ x.pos
  linarith only [x.identity,x.stable,ap f x.mem]

theorem compare (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (l : delta f false i j ≤ 2*α) : angle f i ≤ 3*angle f j := by
  have t := diff mj x.mem a.symm x.good.big false
  rw [Dial.flip,←Mast.sigma a] at t
  linarith only [t,mul_le_mul_of_nonneg_right l (f.ps x.mem).le,x.stable,ap f x.mem]

end Fixed

end
end Voronoi.Pitch
