import Voronoi.PathMoves.Price
import Voronoi.Soft.Model
import Voronoi.NamedPrice.Constant
import Voronoi.Exponent.Codes

/-!
# Using chord length for selected pairs and diameter elsewhere
-/

namespace Voronoi.PathLengths

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows PathMoves
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {x₀ y₀ : S.label} {I₀ : Fin 5 → Finset S.label}

def length (S : Sample R3 (some d)) (P₀ : S.label → S.label → Prop)
    (I : Finset S.label) (x y : S.label) :=
  if P₀ x y then ShortPairs.length S I x y else S.d I

theorem close {I : Finset S.label} (h : S.Hit I x₀ y₀)
    (p : TwoScales.Small S O (ShortPairs.length S I x₀ y₀) I (TwoScales.head a x₀ y₀))
    (z : S.label) (m : z = x₀ ∨ z = y₀) :
    dist (S.Q I z) O ≤ 2*ShortPairs.length S I x₀ y₀ := by
  let l := ShortPairs.length S I x₀ y₀
  let x := TwoScales.head a x₀ y₀
  have v : dist (S.Q I z) (S.Q I x) ≤ l := by
    unfold x
    rcases TwoScales.here a x₀ y₀ with q|q <;> rw [q] <;> rcases m with rfl|rfl
    · simpa only [dist_self] using (ShortPairs.length_pos h).le
    · rw [dist_eq_norm]; exact le_rfl
    · rw [dist_comm,dist_eq_norm]; exact le_rfl
    simpa only [dist_self] using (ShortPairs.length_pos h).le
  unfold TwoScales.Small at p
  linarith only [dist_triangle (S.Q I z) (S.Q I x) O,v,p,ShortPairs.length_pos h]

end
end Voronoi.PathLengths
