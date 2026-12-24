import Voronoi.Partner.Power

/-!
# Estimating the transverse error of the test point
-/

namespace Voronoi.Partner

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}
open Bend
variable {big : Bool}
open Rings

theorem slip (one : 1 ≤ T) (pd : 0 < d)
    (w : 0 ≤ A) (s : 0 ≤ σ)
    (h : 10^8*A*T^9 ≤ L) (g : 10^8*σ*T^9*d ≤ L)
    (p : 0 < ρ) (r : ρ ≤ T) (b : B ≤ L) (l : L ≤ d)
    (m : M ≤ T*d) (j : E ≤ A + M*σ) :
    T^8 * (E + ρ*B*σ) ≤ L := by
  have t := zero_lt_one.trans_le one
  have x := mul_le_mul_of_nonneg_right m s
  have y := mul_le_mul_of_nonneg_left (b.trans l) p.le
  have z := mul_le_mul_of_nonneg_right r pd.le
  have a := mul_le_mul_of_nonneg_right (y.trans z) s
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one
    (by decide : (8:ℕ) ≤ 9)) w
  have q := mul_le_mul_of_nonneg_left (add_le_add (j.trans (add_le_add_right x A)) a)
    (pow_pos t 8).le
  linarith only [q,c,h,g,mul_nonneg w (pow_pos t 9).le,
    mul_nonneg (mul_nonneg s (pow_pos t 9).le) pd.le]

theorem errors (t : 10^10 ≤ T) (p : 0 < ρ) (r : 1 ≤ T*ρ)
    (x : 0 ≤ E) (y : E ≤ C) (h : T^8 * C ≤ L) (l : 0 < L)
    (pd : 0 < d) (v : B ≤ L) (g : R ≤ T^7*d) :
    E^2/ρ ≤ L^2 ∧ 2*B*E ≤ 2*L^2 ∧ 10000 * R * C ≤ d*L := by
  have z : 1 ≤ T := by linarith
  have q := x.trans y
  have m : T*E ≤ L :=
    (mul_le_mul (by simpa using pow_le_pow_right₀ z (show (1:ℕ) ≤ 8 by decide)
      : T ≤ T^8) y x (pow_nonneg (by linarith : 0 ≤ T) 8)).trans h
  have a : E ≤ L := (le_mul_of_one_le_left x z).trans m
  have j := mul_le_mul_of_nonneg_left h pd.le
  refine ⟨?_,?_,?_⟩
  · have u := mul_le_mul_of_nonneg_right r x
    have e : E ≤ L * ρ := by
      linarith only [u,mul_le_mul_of_nonneg_right m p.le]
    apply (div_le_iff₀ p).mpr
    linarith only [mul_le_mul e a x (mul_pos l p).le]
  · linarith only [mul_le_mul v a x l.le]
  have b := mul_le_mul_of_nonneg_right t (mul_nonneg (mul_nonneg
    (pow_nonneg (by linarith : 0 ≤ T) 7) pd.le) q)
  linarith only [b,j,mul_le_mul_of_nonneg_right g q,mul_pos pd l]

/-- Use the order in which the signed station change points
towards the old partner. Absorb the negative square if the
radius decreases. -/
theorem signed {w b : ℝ} (t : 10^10 ≤ T) (p : 0 < ρ) (r : 1 ≤ T*ρ)
    (x : 0 ≤ E) (y : E ≤ C) (h : T^8 * C ≤ L) (l : 0 < L)
    (v : |b| ≤ L) (b₁ : L ≤ 2*|b|) (g : R ≤ T^7*d) (j : 10^10*L ≤ d)
    (sign : 0 ≤ w*b)
    (test : 2*w*b+(ρ-1)*b^2 ≤ E^2/ρ + 2*|b| *E + 2*R*C) :
    10*|w| < d := by
  have pd : 0 < d := by linarith
  obtain ⟨a,u,e⟩ := errors t p r x y h l pd v g
  have s : b^2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) v 2
  have z : |w| *L ≤ 2*w*b := by
    have q := mul_le_mul_of_nonneg_left b₁ (abs_nonneg w)
    rw [←mul_assoc,mul_comm _ (2:ℝ),mul_assoc,←abs_mul,abs_of_nonneg sign] at q
    simpa only [mul_assoc] using q
  apply lt_of_mul_lt_mul_right _ l.le
  linarith only [a,u,e,s,test,z,mul_nonneg p.le (sq_nonneg b),
    mul_le_mul_of_nonneg_right j l.le,mul_pos pd l]

end
end Voronoi.Partner
