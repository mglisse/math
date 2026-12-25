import Voronoi.PinnedScale.Change

/-!
# A fixed contact color and a small first contact on every row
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

structure Tagged (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ) (tag : Breadth.Keys S q)
    (j₀ : Fin q) (η K : ℝ) : Prop extends Series T V E L w Y G where
  rule : Law S w tag η K
  large : 1 ≤ G
  py : 0 < η
  highG : 20000 ≤ η*G
  bigK : 100 ≤ K
  small : ∀ e ∈ E, ∀ i j, G*‖contact T i e false-Y e‖ ≤ w (T.X j e)
  color : ∀ e ∈ E, ∀ i, tag (T.X i e) (T.l e).1 = j₀

namespace Tagged
variable (p : Tagged T V E L w Y G tag j₀ η K)
include p

theorem pg : 0 < G := zero_lt_one.trans_le p.large

theorem grow (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    16384*w (T.X i e) < η*w (T.X j z) := by
  have t := p.pos m i
  linarith only [t,mul_le_mul_of_nonneg_right p.highG t.le,
    mul_le_mul_of_nonneg_left (p.later _ _ m _ u eq _ _ lt) p.py.le]

end Tagged

end
end Voronoi.PinnedScale
