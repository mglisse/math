import Voronoi.LocalKeys.Pieces

/-!
# Embedding integer indices on a geometric progression
-/

namespace Voronoi.BandKeys

open Finset Exponent Exponent.Count StarTriples Compression LocalKeys
open scoped Classical
noncomputable section

variable {α β Z : Type} [LinearOrder α]
variable {E : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {M : Finset (Finset α)} {s t : ℤ} {r : Finset α → ℤ}
variable {n h L J : ℕ} {a : Bool} {K : ℝ} {T : Rows α Z n}

def key (r : Finset α → ℤ) (i : Finset α) := (2:ℝ)^(r i)

omit [LinearOrder α] in
theorem pos (r : Finset α → ℤ) (i) : 0 < key r i := by
  unfold key
  positivity

theorem increase (h : s < t) : 2*(2:ℝ)^s ≤ (2:ℝ)^t := by
  have e : 2*(2:ℝ)^s = (2:ℝ)^(s+1) := by rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]
  rw [e]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem base (v : 0 < dist ((2:ℝ)^s) ((2:ℝ)^t)) :
    (2:ℝ)^t ≤ 2*dist ((2:ℝ)^s) ((2:ℝ)^t) := by
  rw [Real.dist_eq]
  rcases lt_trichotomy s t with l|rfl|l
  · linarith only [increase l,neg_le_abs ((2:ℝ)^s-2^t)]
  · simp at v
  linarith only [increase l,le_abs_self ((2:ℝ)^s-2^t),show 0 < (2:ℝ)^t by positivity]

theorem upper (v : 0 < dist ((2:ℝ)^s) ((2:ℝ)^t)) :
    (2:ℝ)^s ≤ 3*dist ((2:ℝ)^s) ((2:ℝ)^t) := by
  have g := base v
  rw [Real.dist_eq] at g ⊢
  linarith only [g,le_abs_self ((2:ℝ)^s-2^t)]

end
end Voronoi.BandKeys
