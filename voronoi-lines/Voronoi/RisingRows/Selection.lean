import Voronoi.Exponent.Codes
import Voronoi.HeightPaths.Codes
import Voronoi.SixEdges.Orders

/-!
# Two consecutive matches from a bounded alphabet
-/

namespace Voronoi.RisingRows

open Finset Exponent Exponent.Count Exponent.Nearest HeightPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {a h : ℝ} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

/-- The second coloring is chosen after seeing the index k. -/
theorem three [Fintype α] (c : Fin n → α) (t : Fin n → Fin n → α)
    (price : Fintype.card α ≤ k) (many : k*(k+1) < n) :
    ∃ i j l, i < j ∧ j < l ∧ c j = c l ∧ t l i = t l j := by
  obtain ⟨_,u,same⟩ := repeated c ((Nat.mul_le_mul_right (k+1) price).trans_lt many)
  let l := u (Fin.last (k+1))
  let v (i : Fin (k+1)) := u i.castSucc
  have b : Fintype.card α * 1 < k+1 := by omega
  obtain ⟨_,w,e⟩ := repeated (fun i => t l (v i)) b
  exact ⟨v (w 0),v (w 1),l,u.strictMono (Fin.castSucc_lt_castSucc_iff.mpr
    (w.strictMono (by decide))),u.strictMono (Fin.castSucc_lt_last _),
    (same _).trans (same _).symm,(e 0).trans (e 1).symm⟩

def words (q m : ℕ) := m^((9*q+6)^2)

def steps (q m : ℕ) := words q m * (words q m + 1) + 1

theorem few (G : TestGraph S q) (pos : 1 ≤ m) :
    Fintype.card (G.edge → Fin m) ≤ words q m := by
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right pos G.few

end
end Voronoi.RisingRows
