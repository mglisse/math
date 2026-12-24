import Voronoi.Bend.Witness
import Voronoi.Offsets.Jump
import Voronoi.Offsets.Order
import Voronoi.Offsets.Groups

/-!
# Scale bounds for the small H case
-/

namespace Voronoi.Mast

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Bend (Small reach)

theorem scale (mi : i ∈ S.M) (x : Small f i) : 10^40*f.H i ≤ f.t i := by
  have v := Bend.gap f mi (by decide : (950:ℤ) < 1000)
  norm_num at v
  unfold Bend.Small at x
  linarith only [v,Bend.pressure f mi,x,f.ratio mi]

theorem low (mi : i ∈ S.M) (x : Small f i) : f.H i ≤ f.t i :=
  le_trans (le_mul_of_one_le_left (f.ratio mi).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))) (scale mi x)

theorem high (s : Scene f) (mi : i ∈ S.M) (x : Small f i) :
    10^25*f.H i ≤ (s.far i).radius := by
  have z : (10:ℝ)^25 ≤ Ticks.pow16 25 := by norm_num [Ticks.pow16]
  apply (mul_le_mul z x (f.ratio mi).le (Ticks.pos _).le).trans
  unfold reach
  rw [s.outer mi,←Ticks.add,Ticks.le]
  have v := f.outer mi s.offset
  have := f.enough mi
  unfold Scene.U Bend.level
  omega

theorem sigma (h : f.R.short i = f.R.short j) : f.sigma i = f.sigma j := by
  unfold Model.sigma
  rw [(f.same_pair h).1,(f.same_pair h).2]

theorem bound (mi : i ∈ S.M) (x : Small f i) :
    10^8*f.len i ≤ f.sigma i*f.t i := by
  have w := mul_le_mul_of_nonneg_right (scale mi x) (f.ps mi).le
  rw [mul_assoc,f.identity mi] at w
  linarith only [w,f.pl mi]

theorem initial (mi : i ∈ S.M) (x : Small f i) :
    10^40*f.width i < f.sigma i*S.d i := f.limited mi (low mi x)

theorem hit (mj : j ∈ S.M) (h : f.R.short i = f.R.short j) :
    S.Hit j (f.R.x i) (f.R.y i) := by
  rw [(f.same_pair h).1,(f.same_pair h).2]
  exact (f.chord mj).hit

theorem angle (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) :
    S.r i*S.r j*delta f false i j ≤ 16*(S.r j*f.H i+S.r i*f.H j) := by
  have u := (f.chord mi).hit
  have v := hit mj a
  have p := Offsets.two u v (f.tiny_angle mi) (by
    exact (f.group.cap _ mi _ u.left _ mj _ v.left).trans (by linarith only [p.units.narrow]))
  rw [Bend.match_angle a] at p
  apply le_of_mul_le_mul_left _ (f.ps mi)
  have w := mul_le_mul_of_nonneg_left p
    (mul_pos (S.positive_r _ mi) (S.positive_r _ mj)).le
  have l : S.r i*rate S i (f.R.x i) (f.R.y i) = f.H i * f.sigma i :=
    (rate_mul u).trans (f.identity mi).symm
  have r : S.r j*rate S j (f.R.x i) (f.R.y i) = f.H j * f.sigma i := by
    rw [rate_mul v,Bend.match_length a,sigma a,f.identity mj]
  change S.r i*S.r j*(f.sigma i*_) ≤ _ at w
  linarith only [w,congrArg (fun z => S.r j*z) l,congrArg (fun z => S.r i*z) r]

end
end Voronoi.Mast
