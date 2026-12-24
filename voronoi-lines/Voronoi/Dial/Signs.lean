import Voronoi.Dial.Watch

/-!
# Two uses of the same axis give a bound on the turn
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

theorem Turn.amount (t : Turn s e i j) (a : f.R.atEnd e i = f.R.atEnd e j) :
    f.t i ≤ 50*S.r i*delta f e i j := by
  unfold delta pole
  rw [←a]
  exact Stations.Turn.amount t

theorem Turn.direction (t : Turn s e i j) (a : f.R.atEnd e i = f.R.atEnd e j) :
    99*delta f e i j ≤ 100*(value s e i-value s e j) := by
  unfold delta pole value
  rw [←a]
  exact Stations.Turn.angle t

theorem Turn.pos (t : Turn s e i j) (mi : i ∈ S.M) (a : f.R.atEnd e i = f.R.atEnd e j) :
    0 < delta f e i j := by
  have v := S.positive_r _ mi
  exact pos_of_mul_pos_right ((f.pt mi).trans_le (t.amount a)) (by positivity)

theorem Turn.strict (t : Turn s e i j) (mi : i ∈ S.M) (a : f.R.atEnd e i = f.R.atEnd e j) :
    value s e j < value s e i := by
  linarith only [t.direction a,t.pos mi a]

theorem Turn.opposite (u : Turn s e i j) (v : Turn s e j i)
    (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.atEnd e i = f.R.atEnd e j) : False :=
  (u.strict mi a).not_ge (v.strict mj a.symm).le

theorem Watch.turn (h : Watch f e i j (S.d i)) (s : Scene f)
    (a : 10^6 * S.r i ≤ S.r j) : Turn s e i j :=
  h.jump s (mul_le_mul_of_nonneg_right a (sq_nonneg _))

theorem Watch.band (h : Watch f e i j (S.d i)) (s : Scene f)
    (a : Guard.band S i < Guard.band S j) : Turn s e i j := by
  apply h.turn s
  linarith only [Dial.band f h.mem h.later a,S.positive_r _ h.mem]

theorem Watch.test (h : Watch f e i j D) (s : Scene f) (b : S.r i ≤ S.r j)
    (v : 10^9*cost f i D ≤ S.r i*delta f e i j) : Turn s e i j := by
  refine h.large s ((mul_le_mul_of_nonneg_left (lower f h.mem h.size)
      (by norm_num)).trans v) ?_
  exact v.trans (mul_le_mul_of_nonneg_right b (nonneg ..))

/-- The undiscounted smaller radius controls the change of normal.
Only membership of the common line in both marks is used. -/
theorem upper (s : Scene f) (u : Watch f e i j D) (v : Watch f e j i E)
    (b : S.r i ≤ S.r j) :
    S.r i*delta f e i j < 10^9*max (cost f i D) (cost f j E) := by
  by_contra! h
  have a : 10^9*cost f i D ≤ S.r i*delta f e i j :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)).trans h
  have w : 10^9*cost f j E ≤ S.r i*delta f e j i := by
    rw [flip]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)).trans h
  apply (u.test s b a).opposite _ u.mem v.mem u.shared
  exact v.large s (((mul_le_mul_of_nonneg_left (lower f v.mem v.size)
    (by norm_num)).trans w).trans (mul_le_mul_of_nonneg_right b (nonneg ..))) w

end
end Voronoi.Dial
