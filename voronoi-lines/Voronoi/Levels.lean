import Voronoi.Levels.Transfer
import Voronoi.GenericLines

/-!
# Transferring feature bounds from general position without logarithmic loss
-/

namespace Voronoi

open Exponent Exponent.Nearest Arbitrary

/-- A bound for generic inputs transfers to arbitrary inputs with the
same dependence on the number of lines, up to an absolute factor.
The hypothesis is local to sizes at most n, so D may depend on n. -/
theorem line_voronoi_transfer :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (D : ℝ), 1 ≤ D →
    (∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty → L.card ≤ n →
      (∀ i ∈ L, Module.finrank ℝ i.direction = 1) → lineGeneralPosition L →
      ((lineDiagram L).ncard : ℝ) ≤ D * (L.card : ℝ)^2) →
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty → L.card ≤ n →
      (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
      (lineDiagram L).Finite ∧ ((lineDiagram L).ncard : ℝ) ≤ K * D * (L.card : ℝ)^2 := by
  obtain ⟨k,p,u⟩ := Levels.transfer
  refine ⟨2*(k : ℝ),by positivity,?_⟩
  intro n D one generic L ne size dim
  have a : 1 ≤ Fintype.card ↥L := by simpa using Finset.card_pos.mpr ne
  have s : Fintype.card ↥L ≤ n := by simpa using size
  have cost : Arbitrary.GenericCost (Fintype.card ↥L) ⌈D⌉₊ := by
    intro α _ h b F g
    obtain ⟨V,e,hV,pV,count⟩ := Lines.affines g
    have nz : V.Nonempty := Finset.card_pos.mp (by rw [e]; exact h)
    have z := generic V nz (e.le.trans (b.trans s)) hV pV
    rw [e] at z
    rw [card_features] at count
    apply count.trans
    have t := z.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil D)
      (sq_nonneg (Fintype.card α : ℝ)))
    exact_mod_cast t
  choose F eq using fun i : L => Lines.realization (dim i.val i.property)
  have cp : 1 ≤ ⌈D⌉₊ := by exact_mod_cast (one.trans (Nat.le_ceil D))
  obtain ⟨finite,bound⟩ := u a _ cp cost F
  refine ⟨by rw [Lines.diagram_eq eq]; exact finite.image _,?_⟩
  rw [Lines.diagram_card eq]
  have z : (⌈D⌉₊ : ℝ) ≤ 2*D :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ D)).le.trans (by linarith)
  rw [Fintype.card_coe] at bound
  calc
    _ ≤ (k : ℝ) * ((⌈D⌉₊ : ℝ) * (L.card : ℝ)^2) := by exact_mod_cast bound
    _ ≤ (k : ℝ) * (2*D * (L.card : ℝ)^2) := by gcongr
    _ = _ := by ring

end Voronoi
