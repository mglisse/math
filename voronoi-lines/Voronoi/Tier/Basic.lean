import Voronoi.Staircase.Estimate

/-!
# Counting exponentials of the height of a binary tower
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)

def scale (h : ℕ) := 2 ^ logStar h

/-- At level zero, admit polynomials in the tower height or in its
exponential. Each extra level allows one further exponential. -/
inductive Basis
  | height
  | exponential

def weight : Basis → ℕ → ℕ
  | .height => logStar
  | .exponential => scale

def Rate (μ : Basis) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  Poly (weight μ) (fun h => steps d (f h))

abbrev Cost := Rate .exponential

variable {μ : Basis}

theorem zero : Rate μ 0 f ↔ Poly (weight μ) f := Iff.rfl

theorem succ : Rate μ (d+1) f ↔ Rate μ d (fun h => bits (f h)) := Iff.rfl

theorem first : Cost 0 scale := Poly.var

theorem star : Cost 0 logStar := Poly.log_of_exp (f:=logStar) Poly.var

theorem height (μ : Basis) : Rate μ 0 logStar := by
  cases μ with
  | height => exact Poly.var
  | exponential => exact star

theorem Rate.mono (a : Rate μ d f) (p : ∀ h, g h ≤ f h) : Rate μ d g := by
  induction d generalizing f g with
  | zero => exact Poly.mono a p
  | succ d ih =>
    rw [succ] at a ⊢
    exact ih a (fun h => bit_mono (p h))

theorem Rate.const (b : ℕ) : Rate μ d (fun _ => b) := Poly.const (steps d b)

theorem Cost.const (b : ℕ) : Cost d (fun _ => b) := Rate.const b

theorem Rate.relax (a : Rate μ d f) : Cost d f := by
  cases μ with
  | exponential => exact a
  | height => exact Poly.trans (zero.mp star) a

end
end Voronoi.Tier
