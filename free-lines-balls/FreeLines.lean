import FreeLines.Count
import FreeLines.GeneralPosition
import FreeLines.Orthant

/-!
# Many free lines tangent to exactly four disjoint unit balls

See `Verify.lean` for the statement with expanded definitions.
-/

namespace FreeLines

/-- Count obtained by balancing the three independent choices. -/
def lowerBound (n : ℕ) := 4 * ((n-1)/3) * (n/3) * ((n+1)/3)

/-- The free lines are distinct affine subspaces. Each line is a
transverse vertex for the Euclidean squared distance equations. -/
theorem cubic (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ U : Set (Fin n → Space), IsOpen U ∧ U.Nonempty ∧
      ∀ P ∈ U, Many (max D 2) (lowerBound n) P :=
  open_construction (max D 2) ((n-1)/3) (n/3) ((n+1)/3) (by omega)

/-- In particular, we may require algebraic independence, transversality at
every common tangent, and the absence of all fivefold tangencies. Every
listed vertex has a neighborhood modeled on the closed orthant. -/
theorem generic_cubic (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ P : Fin n → Space, Independent P ∧ GeneralPosition P ∧ Separated (max D 2) P ∧
      ∃ S : Finset Line, S.card = lowerBound n ∧ ∀ l ∈ S, Vertex P l ∧ Corner P l := by
  obtain ⟨U,ho,hu,h⟩ := cubic n hn D
  obtain ⟨P,hP,hU⟩ := independent_centers_dense.exists_mem_open ho hu
  obtain ⟨hs,S,hS,hv⟩ := h P hU
  exact ⟨P,hP,Independent.generalPosition hP,hs,S,hS,fun l hl => ⟨hv l hl,(hv l hl).corner⟩⟩

/-- In particular the leading coefficient in the construction is at least 4/27. -/
theorem cubic_coefficient (n : ℕ) :
    4 * (n-3) * (n-2) * (n-1) ≤ 27 * lowerBound n := by
  unfold lowerBound
  calc
    _ ≤ 4 * (3*((n-1)/3)) * (3*(n/3)) * (3*((n+1)/3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)) (by omega)
    _ = _ := by ring

/-- The largest uniform coefficient valid for this count for all n ≥ 4. -/
theorem cubic_rate (n : ℕ) (hn : 4 ≤ n) : n^3 ≤ 16 * lowerBound n := by
  by_cases h : n < 12
  · have cases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let a := (n-1)/3
  let b := n/3
  let c := (n+1)/3
  have ha : n ≤ 4*a := by unfold a; omega
  have hb : n ≤ 4*b := by unfold b; omega
  have hc : n ≤ 4*c := by unfold c; omega
  calc
    n^3 = n*n*n := by ring
    _ ≤ 4*a * (4*b) * (4*c) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 16 * (4*a*b*c) := by ring

end FreeLines
