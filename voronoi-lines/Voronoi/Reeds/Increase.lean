import Voronoi.Reeds.Size

/-!
# Growth and turns along one scalar pair
-/

namespace Voronoi.Reeds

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
open Pitch
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}

structure Change (f : Model S p) (i j : Finset S.label) : Prop where
  up : 10^4*normed f i ≤ normed f j
  low : normed f j ≤ 3*delta f false i j
  high : delta f false i j ≤ 20*normed f j

theorem increase (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀)
    (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (l : stamp f .middle b i < stamp f .middle b j) : Change f i j := by
  have v := d.chosen.increasing d.toFamily mi mj a l
  have t := d.wide mi mj v
  refine ⟨t.le,d.turns mi mj a v false,?_⟩
  linarith only [t,Gauge.normal_rate (d.mem mi) (d.mem mj) a d.aim.caps false,np f (d.mem mi)]

theorem Change.read (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (u : Change f i j) : 10^4*angle f i ≤ angle f j := by
  rw [←Pointer.mul f mi,←Pointer.mul f mj,←Mast.sigma a]
  linarith only [mul_le_mul_of_nonneg_left u.up (f.ps mi).le]

theorem large_name (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀)
    (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (u : q₂ i < q₂ j) (l : stamp f .middle b i < stamp f .middle b j) :
    basic f j ≤ 100*f.len j := by
  have v := increase d mi mj a l
  apply small (d.mem mi) (d.mem mj) a d.aim.caps (v.read (d.mem mi) (d.mem mj) a) v.low
  exact le_trans (le_mul_of_one_le_left (Pointer.positive f (d.mem mi)).le
    (one_le_pow₀ (by norm_num))) (d.separate mi mj a u).le

end
end Voronoi.Reeds
