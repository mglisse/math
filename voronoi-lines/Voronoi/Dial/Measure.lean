import Voronoi.Ramp.Launch
import Voronoi.Interior.Join

/-!
# The price of testing a normal at a given range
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
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}

def cost (f : Model S p) (i : Finset S.label) (D : ℝ) := D^2/f.height i

theorem positive (f : Model S p) (m : i ∈ S.M) (h : 0 < D) : 0 < cost f i D :=
  div_pos (sq_pos_of_pos h) (f.ph m)

theorem identity (f : Model S p) (m : i ∈ S.M) :
    f.t i*f.height i = S.d i^2 := by
  rw [Model.height,←mul_assoc,←f.group.size _ m,pow_two]

theorem exact (f : Model S p) (m : i ∈ S.M) (D : ℝ) :
    cost f i D*S.d i^2 = f.t i * D^2 := by
  rw [← identity f m,mul_left_comm,cost,div_mul_cancel₀ _ (f.ph m).ne']

theorem base (f : Model S p) (m : i ∈ S.M) :
    cost f i (S.d i) = f.t i :=
  (div_eq_iff (f.ph m).ne').mpr (identity f m).symm

theorem mono (f : Model S p) (m : i ∈ S.M) (v : 0 ≤ D) (u : D ≤ E) :
    cost f i D ≤ cost f i E := div_le_div_of_nonneg_right
  (pow_le_pow_left₀ v u _) (f.ph m).le

theorem lower (f : Model S p) (m : i ∈ S.M) (u : S.d i ≤ D) :
    f.t i ≤ cost f i D := (base f m).symm.le.trans (mono f m (S.positive_d _ m).le u)

theorem bounds (f : Model S p) (m : i ∈ S.M) (h : 0 < D) :
    2*Ticks.tick D-D₀[i]+f.q i-1 ≤ Ticks.tick (cost f i D) ∧
    Ticks.tick (cost f i D) ≤ 2*Ticks.tick D-D₀[i]+f.q i+3 := by
  have a := Ticks.pow h 2
  norm_num only [Nat.cast_ofNat] at a
  have := Ticks.div (sq_pos_of_pos h) (f.ph m)
  have := f.lowered m
  unfold cost Model.diam
  omega

theorem uniform (s : Scene f) (m : i ∈ S.M) :
    Ticks.tick (cost f i (1000*(s.coarse i).radius)) ≤
      2*s.W i-D₀[i]+f.q i+10 := by
  have z : (1000:ℝ) ≤ Ticks.pow16 3 := by norm_num [Ticks.pow16]
  have v := (s.coarse i).pos
  have d := mul_pos (by norm_num : (0:ℝ) < 1000) v
  have l := Ticks.between v d (mul_le_mul_of_nonneg_right z v.le)
  have eq : Ticks.tick (s.coarse i).radius = s.W i := by rw [s.basic m,Ticks.exact_level]
  rw [eq] at l
  have u := bounds f m d
  omega

theorem band (f : Model S p) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : Guard.band S i < Guard.band S j) : 10^16*S.r i ≤ S.r j :=
  (mul_le_mul_of_nonneg_right p.bands (S.positive_r _ mi).le).trans (f.group.bands _ mi _ mj a)

theorem same (mi : i ∈ S.M) (mj : j ∈ S.M) (a : Guard.band S i = Guard.band S j) :
    S.r i ≤ 2*S.r j :=
  (Dyadic.band (S.positive_r _ mi) (x:=S.r j) a).2.trans
    (mul_le_mul_of_nonneg_left (Dyadic.lower (S.positive_r _ mj)) (by norm_num))

end
end Voronoi.Dial
