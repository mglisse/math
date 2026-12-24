import Voronoi.Bend.Levels

/-!
# The transverse width budget at large H
-/

namespace Voronoi.Bend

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
variable {a₁' b₁' : ℤ}

theorem starts (f : Model S p) (mi : i ∈ S.M) : S.d i ≤ reach f i 900 := by
  apply le_of_lt
  apply Ticks.below
  have := f.enough mi
  unfold level Model.diam
  omega

theorem limit (f : Model S p) (mi : i ∈ S.M) : reach f i 900 ≤ f.t i :=
  (sooner f mi (by decide : (900:ℤ) ≤ 1000)).trans (pressure f mi)

theorem leave (mi : i ∈ S.M) (h : Big f i) : 10^8*f.sigma i*reach f i 900 ≤ f.len i := by
  have y := (gap f mi (by decide : (900:ℤ) < 950)).trans h
  have l := mul_le_mul_of_nonneg_right y (f.ps mi).le
  rw [f.identity mi] at l
  linarith only [l,mul_pos (pos f i 900) (f.ps mi)]

theorem width (mi : i ∈ S.M) (h : Big f i) :
    10^8*f.width i*reach f i 900 ≤ S.d i*f.len i := by
  have w : 0 ≤ f.width i := le_trans (show 0 ≤ Soft.size S i (f.R.x i) (f.R.y i) from norm_nonneg _) (f.chord mi).first.le
  have z := mul_pos (S.positive_d _ mi) (f.pl mi)
  rcases (f.chord mi).width with v|v
  · change 10^40*f.width i < f.a i*f.len i at v
    have r := mul_le_mul_of_nonneg_right v.le (f.pt mi).le
    rw [f.group.size _ mi] at z ⊢
    linarith only [r,z,mul_le_mul_of_nonneg_left (limit f mi) w]
  change 10^40*f.width i < f.sigma i*S.d i at v
  linarith only [mul_le_mul_of_nonneg_right v.le (pos f i 900).le,
    mul_le_mul_of_nonneg_left (leave mi h) (S.positive_d _ mi).le,z]

theorem ready (mi : i ∈ S.M) (h : Big f i) :
    Passes.Ready S f.a f.t i (f.R.x i) (f.R.y i) (reach f i 900) := by
  have v := width mi h
  have w : 0 ≤ f.width i := le_trans (show 0 ≤ Soft.size S i (f.R.x i) (f.R.y i) from norm_nonneg _) (f.chord mi).first.le
  refine ⟨(f.chord mi).hit,by linarith only [f.group.small i mi,p.units.narrow,f.pa mi],?_,?_,?_,?_,limit f mi,leave mi h⟩
  · intro y hy
    linarith only [f.group.dir _ mi _ hy _ mi _ (f.chord mi).hit.left,p.units.narrow]
  · change 10^8 * f.len i ≤ S.d i
    linarith only [Dial.short f mi,f.pl mi]
  · rw [(f.chord mi).first]
    change 10*f.width i ≤ f.len i
    apply le_of_mul_le_mul_left _ (S.positive_d _ mi)
    linarith only [v,mul_le_mul_of_nonneg_left (starts f mi) w,mul_pos (S.positive_d _ mi) (f.pl mi)]
  rw [(f.chord mi).first]
  exact v

end
end Voronoi.Bend
