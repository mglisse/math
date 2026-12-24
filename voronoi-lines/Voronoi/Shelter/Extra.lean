import Voronoi.Shelter.Probe

/-!
# A far contact forces a large change of normal
-/

namespace Voronoi.Shelter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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

namespace Comparison
variable (h : Comparison f i j)
include h

theorem extra (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (a : f.R.atEnd e i = f.R.atEnd e k)
    (b : 10*dist (point f e k) (point f e i) ≤ S.d j)
    (g : 10^6 * S.r i ≤ S.r k) :
    f.t j ≤ 100*S.r i*delta f e i k := by
  have v : 10^6*S.r i*inner ℝ (pole f e k) (arm f e j) ≤ 2*S.d j^2 := by
    rcases le_total 0 (inner ℝ (pole f e k) (arm f e j)) with l|l
    · exact (mul_le_mul_of_nonneg_right g l).trans (h.avoid mi mj mk a b)
    have r := S.positive_r _ mi
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) l).trans (by positivity)
  apply le_of_mul_le_mul_right _ (f.ph mj)
  linarith only [v,h.probe mi mj e, Dial.identity f mj,sq_nonneg (S.d j),
    mul_le_mul_of_nonneg_left (change f mj e i k) (S.positive_r _ mi).le]

end Comparison

namespace Cover
variable (h : Cover f i j)
include h

theorem high (s : Scene f) (mi : i ∈ S.M) : s.W i + 100 ≤ D₀[j] := by
  have : 16777216*(s.W i-D₀[i]) < f.q i := (f.w mi s.offset).2
  have := h.grows mi
  have := f.enough mi
  omega

theorem test (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (a : f.R.atEnd e i = f.R.atEnd e k)
    (l : s.coarse i ≤ s.bottom k) (g : Guard.band S i < Guard.band S k) :
    S.d j ≤ 100*S.r i*delta f e i k := by
  apply (late f mj).trans
  apply (h.compare mi mj).extra mi mj mk a
  · have w : Ticks.tick (s.coarse i).radius = s.W i := by rw [s.basic mi,Ticks.exact_level]
    have big := Ticks.jump (s.coarse i).pos (S.positive_d _ mj)
      (by norm_num [Ticks.pow16] : (1000:ℝ) ≤ Ticks.pow16 3)
      (by have z := h.high s mi; unfold Model.diam at z; omega)
    exact (watch mi mk a l).shift.trans big.le
  linarith only [Dial.band f mi mk g,S.positive_r _ mi]

end Cover

end
end Voronoi.Shelter
