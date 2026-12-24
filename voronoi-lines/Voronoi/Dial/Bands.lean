import Voronoi.Dial.Cells

/-!
# On a long pair the band cannot go down at the next coarse level
-/

namespace Voronoi.Dial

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

theorem price (s : Scene f) (mi : i ∈ S.M) :
    Ticks.tick (cost f i (1000*(s.coarse i).radius)) ≤ D₀[i]+2*f.q i := by
  have v := uniform s mi
  have l : 16777216*(s.W i-D₀[i]) < f.q i := (f.w mi s.offset).2
  have := f.enough mi
  omega

theorem cheap (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (v : D₀[i] + 500*f.q i < D₀[j]) :
    10^15*cost f i (1000*(s.coarse i).radius) < f.t j := by
  have a : (10:ℝ)^15 ≤ Ticks.pow16 15 := by norm_num [Ticks.pow16]
  have b := price s mi
  have t : D₀[j]+f.q j ≤ Ticks.tick (f.t j) := (f.raised mj).1
  have := f.enough mi
  have := f.enough mj
  exact Ticks.jump (positive f mi (mul_pos (by norm_num) (s.coarse i).pos))
    (f.pt mj) a (by omega)

theorem force (s : Scene f) (h : Watch f e i j D)
    (a : S.r j ≤ S.r i) (v : 10^9*cost f i D ≤ S.r j*delta f e i j) :
    Turn s e i j := by
  apply h.large s _ v
  exact ((mul_le_mul_of_nonneg_left (lower f h.mem h.size) (by norm_num)).trans v).trans
    (mul_le_mul_of_nonneg_right a (nonneg ..))

theorem reverse (s : Scene f) (h : Watch f e i j D) (u : Watch f e j i (S.d j))
    (v : 10^15*cost f i D < f.t j) (b : Guard.band S j < Guard.band S i) : False := by
  have g := u.band s b
  have r : S.r j ≤ S.r i := by linarith only [band f u.mem h.mem b,S.positive_r _ u.mem]
  apply g.opposite _ u.mem h.mem u.shared
  apply force s h r
  have w := g.amount u.shared
  rw [flip] at w
  linarith only [v,w,positive f h.mem h.pd]

theorem ordered (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (l : s.coarse j < s.coarse i) (h : s.coarse i ≤ s.bottom j) :
    Guard.band S i ≤ Guard.band S j := by
  have v := Ramp.descend mj mi a.symm l (h.trans (s.chain mj).1)
  exact le_of_not_gt (reverse s (watch mi mj (congrArg Prod.fst a) h)
    (watch_above mi mj a l h) (cheap s mi mj v))

theorem scale (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (l : s.coarse j < s.coarse i) (h : s.coarse i ≤ s.bottom j)
    (b : Guard.band S i < Guard.band S j) :
    S.r i*delta f e i j < 10^9*f.t j := by
  have v := Ramp.descend mj mi a.symm l (h.trans (s.chain mj).1)
  have w := cheap s mi mj v
  have r : S.r i ≤ S.r j := by linarith only [band f mi mj b,S.positive_r _ mi]
  have u := upper s (watch mi mj (congrArg Prod.fst a) h) (watch_above mi mj a l h) r
  have z : cost f i (1000*(s.coarse i).radius) ≤ f.t j := by
    linarith only [w,f.pt mj]
  rwa [base f mj,max_eq_right z] at u

end
end Voronoi.Dial
