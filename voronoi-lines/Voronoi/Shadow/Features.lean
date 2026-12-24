import Voronoi.Shadow.Skew
import Voronoi.Shadow.Double
import Voronoi.Levels.Transfer

/-!
# A conditional bound on arbitrary lines from exact triples alone
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

open Budget

theorem SkewCost.generic (K : ℕ)
    (h : ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
      ∀ L : α → Site R3, Generic L → (features L).Finite ∧
        (features L).ncard ≤ ((Fintype.card α)^2 +
          (realized L 1).card + (realized L 2).card)*K)
    (g : SkewCost n d) (p : 1 ≤ d) :
    GenericCost n (K * (20738 * d^2)) := by
  intro ι _ q u F f
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨_,w⟩ := h q F f
  rw [card_features] at w
  have b := Nat.add_le_add (Nat.add_le_add (le_refl ((Fintype.card ι)^2))
    ((g q u F f.skew _ (realized_family F 1)).trans (Nat.mul_le_mul_left _
      ((support_bound (M:=realized F 1) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])))))
    ((g.four u f.skew (realized_family F 2)).trans (Nat.mul_le_mul_left _
      ((support_bound (M:=realized F 2) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ]))))
  have a : 1+d+(144*d)^2 ≤ 20738 * d^2 := by nlinarith
  exact (w.trans (Nat.mul_le_mul_right _ b)).trans (by
    convert Nat.mul_le_mul_left K (Nat.mul_le_mul_right (Fintype.card ι ^ 2) a) using 1 <;> ring)

def SkewEstimate := ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n → SkewCost n ((Nat.log 2 (levels n)+2)^k)

/-- The weaker of our two hypotheses suffices for features alone.
The perturbation step has no logarithmic loss. -/
theorem exact_features (g : SkewEstimate) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ ((lineDiagram L).ncard:ℝ) ≤
        C * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨k,g⟩ := g
  obtain ⟨K,pos,f⟩ := feature_factor
  obtain ⟨B,h,t⟩ := Levels.transfer
  have pK : 0 < K := pos
  have pX : 0 < B*K*20738 := by positivity
  refine ⟨_,k*2,Repetition.constant_pos pX 0 (k*2),?_⟩
  intro L l m
  choose F eq using fun i : L => Lines.realization (m i.val i.property)
  have p : 1 ≤ Fintype.card ↥L := by simpa using card_pos.mpr l
  let d := (Nat.log 2 (levels (Fintype.card ↥L))+2)^k
  have dp : 1 ≤ d := by unfold d; exact one_le_pow₀ (by omega)
  obtain ⟨a,b⟩ := t p _ (show 0 < K*(20738*d^2) by positivity) (SkewCost.generic K f (g _ p) dp) F
  refine ⟨?_,?_⟩
  · rw [Lines.diagram_eq eq]
    exact a.image _
  rw [Lines.diagram_card eq]
  have v := Repetition.convert_count (d:=0) (X:=B*K*20738) (m:=(Fintype.card ↥L)^2)
    (k:=k*2) (Y:=(features F).ncard) p
    (by rw [pow_mul]; exact b.trans_eq (by unfold d; ring))
  simpa only [Fintype.card_coe,Nat.cast_pow,pow_zero,mul_one] using v

end
end Voronoi.Shadow
