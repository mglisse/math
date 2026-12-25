import Voronoi.BoxKeys.Sign

/-!
# Controlling the translation from a neighboring core
-/

namespace Voronoi.BoxKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

def shift (p : Finset S.label → R3) (T : Rows S.label Z n) (e : Z) (i : Fin n) :=
  p (T.X i e) - p (T.C e)

theorem shift_norm : ‖shift (S:=S) p T e i‖ = T.rad p e i := (dist_eq_norm ..).symm

variable (d₀ : Boxes S D p) (w : Gaps S.M p T V E L K)
variable (l₀ : e ∈ E) (m₀ : z ∈ E) (eq : V a e = V a z) (lt : i < j)
include d₀ w l₀ m₀ eq

theorem estimate (k : 1 ≤ K) (hx : l ∈ T.X i e) (hy : l' ∈ T.X j z) :
    ‖S.Q (T.X j z) l'-S.Q (T.X i e) l-shift (S:=S) p T z j‖ ≤
      4*D+2*T.rad p e i := by
  let X := S.Q (T.X i e) l
  let Y := S.Q (T.X j z) l'
  let A := p (T.X i e)
  let B := p (T.X j z)
  let P := p (T.C e)
  let Q := p (T.C z)
  have f : dist P Q ≤ dist A P :=
    (le_mul_of_one_le_left dist_nonneg k).trans (w.close a _ l₀ _ m₀ eq i)
  have r : dist X A ≤ 2*D := d₀.near _ (w.next l₀ i) _ hx
  have t : dist Y B ≤ 2*D := d₀.near _ (w.next m₀ j) _ hy
  change ‖Y-X-(B-Q)‖ ≤ 4*D+2*dist A P
  rw [show Y-X-(B-Q) = (Y-B)-(X-Q) by abel]
  refine (norm_sub_le _ _).trans ?_
  rw [← dist_eq_norm,← dist_eq_norm]
  linarith only [f,t,r,dist_triangle X A Q,dist_triangle A P Q]

end
end Voronoi.BoxKeys
