import Voronoi.PinnedScale.Choice

/-!
# One spare row controls variation across incident pairs
-/

namespace Voronoi.PinnedScale

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

namespace Tagged
variable (p : Tagged T V E L w Y G tag j₀ η K)
include p

theorem adjacent (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : l < i) (j : Fin n) :
    ‖contact T j z false-contact T i e false‖ ≤ η*w (T.X i e) := by
  have t := p.later _ _ u _ m eq.symm _ _ lt
  have d := (le_mul_of_one_le_left (p.pos u l).le p.large).trans t
  have x := norm_sub_le_norm_sub_add_norm_sub (contact T j z false) (Y z) (contact T i e false)
  have y := norm_sub_le_norm_sub_add_norm_sub (contact T i e false) (Y e) (Y z)
  rw [norm_sub_rev (Y z)] at x
  apply le_of_mul_le_mul_left _ p.pg
  linarith only [mul_le_mul_of_nonneg_left x p.pg.le,mul_le_mul_of_nonneg_left y p.pg.le,
    p.small _ u j l,d,p.small _ m i i,p.close _ _ m _ u eq i,
    mul_le_mul_of_nonneg_right p.highG (p.pos m i).le,p.pos m i]

theorem compare (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (early : l < i)
    (lt : i < j) : S.d (T.X i e) = w (T.X i e) ∧
      slope T i e ≤ K*‖normalAt T i e-normalAt T j z‖ ∧
      ‖normalAt T i e-normalAt T j z‖ ≤ K*slope T i e :=
  have b := p.outer _ m i
  have c := p.outer _ u j
  p.rule _ b.mem _ b.left _ c.mem _ c.left ((p.color _ m i).trans (p.color _ u j).symm)
    (p.adjacent m u eq early j) (p.grow m u eq lt)

end Tagged

end
end Voronoi.PinnedScale
