import Voronoi.WideRows.Cost
import Voronoi.BandCost.Layers
import Voronoi.LocalMount.Fees

/-!
# Reading the radius band at equal positions
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

theorem radius (key : RadialKeys.Keys S S.d η B p) (pc : 1 ≤ C) (h : Guard.Wide C S)
    (m : I ∈ S.M) (l : I' ∈ S.M) (e : p I = p I') :
    S.r I' < (8*C)*S.r I := by
  have a : S.d I ≤ 2*S.r I := (S.s.mark _ m).cap
  have b := key.same _ l _ m e.symm
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left a
    (by norm_num : (0:ℝ) ≤ 2))) (zero_le_one.trans pc)
  linarith only [c,h _ l,mul_pos (zero_lt_one.trans_le pc) (S.positive_r _ m)]

theorem band (key : RadialKeys.Keys S S.d η B p) (pc : 1 ≤ C) (h : Guard.Wide C S)
    (g : Breadth.BandGap (8*C) S) (m : I ∈ S.M) (l : I' ∈ S.M) (e : p I = p I') :
    Guard.band S I = Guard.band S I' := by
  rcases lt_trichotomy (Guard.band S I) (Guard.band S I') with u|u|u
  · exact ((radius key pc h m l e).not_ge (g _ m _ l u)).elim
  · exact u
  exact ((radius key pc h l m e.symm).not_ge (g _ l _ m u)).elim

theorem separate {χ : Option ℕ} {P Q : Sample R3 χ → Prop}
    (J : ℝ) (pay : Guard.Bound P (Rate .height 1))
    (v : ∀ S, Q S → ∀ M (m : M ⊆ S.M), Breadth.BandGap J (S.within M m) →
      P (S.within M m)) : Guard.Bound Q (Rate .height 1) := by
  obtain ⟨b,h⟩ := pow_unbounded_of_one_lt J (by norm_num : (1:ℝ) < 2)
  refine BandCost.layers pay (Rate.const (b+1)) ?_
  intro S l
  let z := fun i => Dyadic.color b (S.r i)
  refine ⟨Fin (b+1),z,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  apply v S l _ sub
  intro x m y n u
  exact (Dyadic.gap h.le (S.positive_r _ (sub m)) (S.positive_r _ (sub n))
    ((mem_fiber.mp m).2.trans (mem_fiber.mp n).2.symm) u).le

end
end Voronoi.WideRows
