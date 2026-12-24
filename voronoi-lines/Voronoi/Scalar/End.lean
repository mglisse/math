import Voronoi.Scalar.Small

/-!
# One turn pays for both ends of a jump on a key
-/

namespace Voronoi.Scalar

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

theorem span_radius (s : Scene f) (mi : i ∈ S.M) (h : zone ≠ .stable) :
    10^100*(s.coarse i).radius ≤ S.r i * width f zone i := by
  rw [Pointer.width,mul_div_cancel₀ _ (S.positive_r _ mi).ne',eq_size f h]
  linarith only [Peak.pin s mi,(s.coarse i).pos,Rings.basic f (mode zone) mi]

namespace Clock
variable (c : Clock s I .low b ε K₀ n)
include c

theorem jump (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (r : f.R.short k = f.R.short j)
    (l : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b j)
    (u : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b k) (e) :
    width f .low k + width f .low j ≤ delta f e i j := by
  have t := (abs_le.mp (c.shift mk mj r e)).1
  have a := (le_abs_self _).trans (step_bound f e b i j)
  unfold step at t a
  linarith only [a,t,l,u,(buffer f c.scalar b (c.mem mi) e).2,
    (buffer f c.scalar b (c.mem mj) e).1,(buffer f c.scalar b (c.mem mk) e).1,
    width_pos f (c.mem mi) .low,width_pos f (c.mem mk) .low,width_pos f (c.mem mj) .low]

theorem capacity (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (r : f.R.short k = f.R.short j) (z : Guard.band S k = Guard.band S j)
    (l : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b j)
    (u : stamp f .low b i + 2*10^6 * width f .low i ≤ stamp f .low b k) (e) :
    10^21 * max (s.coarse k).radius (s.coarse j).radius ≤ S.r j * delta f e i j := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^21)]
  have w := mul_le_mul_of_nonneg_left (c.jump mi mj mk r l u e) (S.positive_r _ (c.mem mj)).le
  have g := mul_le_mul_of_nonneg_right (Dial.same (c.mem mk) (c.mem mj) z)
    (width_pos f (c.mem mk) .low).le
  apply max_le <;> linarith only [w,g,span_radius s (c.mem mk) c.scalar,
    span_radius s (c.mem mj) c.scalar,(s.coarse k).pos,(s.coarse j).pos]

end Clock

end
end Voronoi.Scalar
