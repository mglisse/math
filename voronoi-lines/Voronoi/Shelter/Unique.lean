import Voronoi.Shelter.Extra

/-!
# A single radius band per long pair in a coarse cell of removed marks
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

theorem cheap (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (a : s.W i = s.W k) :
    10^11*cost f k (1000*(s.coarse k).radius) < S.d j := by
  have b : 33554432*f.q k ≤ 33554433*f.q i :=
    s.chart.close mk mi (s.chart.matching mi mk a).symm
  have c : 16777216*(s.W k-D₀[k]) < f.q k := (f.w mk s.offset).2
  have d : 16777216*(s.W i-D₀[i]) < f.q i := (f.w mi s.offset).2
  have l := Dial.uniform s mk
  have := f.enough mi
  have := h.gap
  apply Ticks.jump (Dial.positive f mk (mul_pos (by norm_num) (s.coarse k).pos))
    (S.positive_d _ mj) (by norm_num [Ticks.pow16] : (10:ℝ)^11 ≤ Ticks.pow16 11)
  change 11 + _ < D₀[j]
  omega

theorem first (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (a : f.R.atEnd e i = f.R.atEnd e k)
    (l : s.coarse i = s.coarse k) : Guard.band S k ≤ Guard.band S i := by
  by_contra! g
  have w : s.W i = s.W k := Ticks.strict.injective (by rw [←s.basic mi,←s.basic mk,l])
  have v := h.test s mi mj mk a (l.le.trans (branch s mk)) g
  have r : S.r i ≤ S.r k := by linarith only [Dial.band f mi mk g,S.positive_r _ mi]
  have z := Dial.upper s (watch_same mi mk a l) (watch_same mk mi a.symm l.symm) r
  rcases max_choice (cost f i (1000*(s.coarse i).radius)) (cost f k (1000*(s.coarse k).radius)) with u|u
  · rw [u] at z
    linarith only [z,v,h.cheap s mi mj mi rfl]
  rw [u] at z
  linarith only [z,v,h.cheap s mi mj mk w]

theorem single (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M) (ml : l ∈ S.M)
    (b : Cover f k l) (a : f.R.long e i = f.R.long e k)
    (z : s.coarse i = s.coarse k) : Guard.band S i = Guard.band S k := by
  have q : f.R.atEnd e i = f.R.atEnd e k := congrArg Prod.fst a
  exact le_antisymm (b.first mk ml mi q.symm z.symm) (h.first mi mj mk q z)

end Cover

end
end Voronoi.Shelter
