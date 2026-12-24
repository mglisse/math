import Voronoi.Sentry.Witness

/-!
# A long pair with two witnesses has small turn
-/

namespace Voronoi.Sentry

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
open Beam

theorem walk (f : Model S p) (e : Bool) (i j k l : Finset S.label) :
    delta f e j l ≤ delta f e i j + delta f e i k + delta f e k l := by
  rw [Dial.flip f e i j]
  unfold delta
  linarith only [norm_sub_le_norm_sub_add_norm_sub (pole f e j) (pole f e i) (pole f e l),
    norm_sub_le_norm_sub_add_norm_sub (pole f e i) (pole f e k) (pole f e l)]

namespace Witness
variable (u : Witness s i j) (v : Witness s k l)
include u v

theorem calm (a : f.R.long e j = f.R.long e l) (g : s.coarse j = s.coarse l)
    (r : S.r j ≤ S.r l) :
    10^10*S.r j*delta f e j l ≤ f.t j := by
  have p := freedom f u.later
  have t := zero_le_one.trans p
  have b := same_fee u.later v.later g
  have q : S.r j*delta f e i k ≤ slack f j*(10^9*fee s j) := by
    rcases le_total (S.r i) (S.r k) with h|h
    · exact le_trans (mul_le_mul_of_nonneg_right u.radii (Dial.nonneg ..))
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (u.estimate v a g h) t))
    have z := v.radii
    unfold slack at z
    rw [←decode u.later v.later g] at z
    rw [Dial.flip,b]
    exact le_trans (mul_le_mul_of_nonneg_right (r.trans z) (Dial.nonneg ..))
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (v.estimate u a.symm g.symm h) t))
  have g' := (mul_le_mul_of_nonneg_right r (Dial.nonneg f e k l)).trans (v.change e)
  rw [←b] at g'
  have y : 0 < fee s j := Ticks.pos _
  linarith only [mul_le_mul_of_nonneg_left (walk f e i j k l) (S.positive_r _ u.later).le,
    g',u.change e,q,le_mul_of_one_le_left y.le p,room s u.later,y]

theorem turn (a : f.R.long e j = f.R.long e l) (g : s.coarse j = s.coarse l) :
    Beam.Pair f e j l := by
  have r := S.positive_r _ u.later
  have t := S.positive_r _ v.later
  refine ⟨u.later,v.later,a,?_⟩
  rcases le_total (S.r j) (S.r l) with h|h
  · linarith only [mul_le_mul_of_nonneg_left (u.calm v a g h) t.le,mul_pos r (f.pt v.later)]
  rw [Dial.flip]
  linarith only [mul_le_mul_of_nonneg_left (v.calm u a.symm g.symm h) r.le,mul_pos t (f.pt u.later)]

end Witness

theorem pair (u : Seen s j) (v : Seen s l) (a : f.R.long e j = f.R.long e l)
    (g : s.coarse j = s.coarse l) : Beam.Pair f e j l := by
  obtain ⟨_,u⟩ := u
  obtain ⟨_,v⟩ := v
  exact u.turn v a g

end
end Voronoi.Sentry
