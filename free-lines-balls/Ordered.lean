import Ordered.Count
import FreeLines.GeneralPosition
import FreeLines.Orthant

/-!
# The cubic lower bound with all pairs of off-axis balls

With b + 1 axial balls and m off the axis the count is 4 b (m choose 2).
The configuration also admits a line meeting every open ball.
-/

namespace FreeLines.Ordered

def count (n : ℕ) :=
  let m := 2*n/3
  let b := n-1-m
  2*b*m*(m-1)

theorem cubic (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ U : Set (Fin n → Space), IsOpen U ∧ U.Nonempty ∧ ∀ P ∈ U,
      Many (max D 2) (count n) P ∧ Pierced P :=
  open_set (max D 2) (n-1-2*n/3) (2*n/3) (by omega)

theorem generic_cubic (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ P : Fin n → Space, Independent P ∧ GeneralPosition P ∧ Separated (max D 2) P ∧
      Pierced P ∧ ∃ S : Finset Line, S.card = count n ∧ ∀ l ∈ S, Vertex P l ∧ Corner P l := by
  obtain ⟨U,ho,hu,h⟩ := cubic n hn D
  obtain ⟨P,hP,hU⟩ := independent_centers_dense.exists_mem_open ho hu
  obtain ⟨⟨hs,S,hS,hv⟩,hp⟩ := h P hU
  exact ⟨P,hP,Independent.generalPosition hP,hs,hp,S,hS,fun l hl => ⟨hv l hl,(hv l hl).corner⟩⟩

theorem leading_coefficient (n : ℕ) : 8*(n-3)^3 ≤ 27 * count n := by
  let m := 2*n/3
  let b := n-1-m
  have hb : n-3 ≤ 3*b := by unfold b m; omega
  have hm : 2*(n-3) ≤ 3*m := by unfold m; omega
  have hl : 2*(n-3) ≤ 3*(m-1) := by unfold m; omega
  calc
    _ = 2*(n-3)*(2*(n-3))*(2*(n-3)) := by ring
    _ ≤ 2*(3*b)*(3*m)*(3*(m-1)) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hm) hl
    _ = _ := by change _ = 27 * (2*b*m*(m-1)); ring

theorem cubic_rate (n : ℕ) (hn : 4 ≤ n) : n^3 ≤ 16 * count n := by
  by_cases h : n < 8
  · have cases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> decide
  have t := Nat.pow_le_pow_left (show 5*n ≤ 8*(n-3) by omega) 3
  have l := leading_coefficient n
  linarith

end FreeLines.Ordered
