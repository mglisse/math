import Voronoi.Scalar.Separate

/-!
# Uniform gaps on every long row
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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

namespace Clock
variable (c : Clock s I zone b ε K₀ n)
include c

theorem single (mi : i ∈ I) (mj : j ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (w : stamp f zone b i = stamp f zone b j) :
    Guard.band S i = Guard.band S j := by
  apply (c.similar mi mj r v ?_).1
  rw [w,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) ((width_pos f (c.mem mi) zone).le.trans (le_max_left ..))

theorem gap (mi : i ∈ I) (mj : j ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (w : stamp f zone b i < stamp f zone b j) :
    stamp f zone b i + 10^40 * max (width f zone i) (width f zone j) ≤ stamp f zone b j := by
  by_contra! h
  have x : |stamp f zone b i - stamp f zone b j| ≤ 10^40 * max (width f zone i) (width f zone j) := by
    rw [abs_of_neg (sub_neg.mpr w)]
    linarith only [h]
  have u := c.similar mi mj r v x
  rw [abs_sub_comm,max_comm] at x
  have a := c.similar mj mi r.symm v.symm x
  exact h.not_ge (apart (c.same i mi j mj) (level (c.same i mi j mj) u.2 a.2) w)

end Clock

end
end Voronoi.Scalar
