import Voronoi.Tier.Height

/-!
# A change of input preserves the number of exponentials
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

theorem Room.star : Room logStar :=
  Room.var.mono fun n => by have := height_twice n; omega

theorem Room.scale_of (a : Room f) : Cost 0 (fun h => scale (f h)) := by
  obtain ⟨k,t⟩ := a
  refine (first.mul (.const (2^k))).mono fun h => ?_
  unfold scale
  rw [←pow_add]
  exact power_le (height_le (t h))

theorem Rate.room (a : Rate μ d f) : Room f := by
  have b := a.relax
  clear a
  induction d generalizing f with
  | zero =>
    obtain ⟨k,t⟩ := zero.mp b
    exact ((Room.star.exp.add (.const 2)).power (.const k)).mono t
  | succ d ih =>
    exact (ih (succ.mp b)).exp.mono fun _ => (bits_large _).le

theorem Room.linear (a : Room f) (μ : Basis) : Rate μ 0 (fun h => logStar (f h)) := by
  obtain ⟨k,t⟩ := a
  exact ((height μ).add (.const k)).mono fun h => height_le (t h)

theorem Room.weight_of (a : Room f) (μ : Basis) :
    Rate μ 0 (fun h => weight μ (f h)) := by
  cases μ with
  | height => exact a.linear .height
  | exponential => exact a.scale_of

theorem Rate.input (a : Rate μ d f) (s : Room g) : Rate μ d (fun h => f (g h)) :=
  Poly.trans (zero.mp (s.weight_of μ)) (Poly.pre a g)

end
end Voronoi.Tier
