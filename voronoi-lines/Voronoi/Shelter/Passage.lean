import Voronoi.Shelter.Unique

/-!
# Passing through the diameter of a covering mark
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

namespace Cover
variable (h : Cover f i j)
include h

theorem limit (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (a : f.R.long e i = f.R.long e k) (v : s.coarse k < s.coarse i)
    (l : s.coarse i ≤ s.bottom k) (g : Guard.band S i ≠ Guard.band S k) :
    D₀[j] ≤ Ticks.tick (f.t k) + 100 := by
  have b := (Dial.ordered mi mk a v l).lt_of_ne g
  have y := h.test s mi mj mk (e:=e) (congrArg Prod.fst a) l b
  have w := Dial.scale mi mk a v l b
  have z : (10:ℝ)^11 ≤ Ticks.pow16 100 := by
    exact (by norm_num [Ticks.pow16] : (10:ℝ)^11 ≤ Ticks.pow16 11).trans (Ticks.grow (by decide))
  rw [add_comm]
  apply Ticks.between (f.pt mk) (S.positive_d _ mj)
  linarith only [mul_le_mul_of_nonneg_right z (f.pt mk).le,y,w]

theorem passage (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M) (ml : l ∈ S.M)
    (a : f.R.long e l = f.R.long e k) (b : f.R.long e k = f.R.long e i)
    (x : s.coarse l < s.coarse k) (y : s.coarse k < s.coarse i)
    (z : s.coarse k ≤ s.bottom l) (v : s.coarse i ≤ s.bottom k)
    (g : Guard.band S i ≠ Guard.band S k) :
    s.coarse l ≤ s.cell i D₀[j] :=
  Ramp.cover ml mk a x (z.trans (s.chain ml).1)
    (y.le.trans (s.contains ..)) (h.limit mi mj mk b.symm y v g)

end Cover

end
end Voronoi.Shelter
