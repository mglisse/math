import Voronoi.Arbitrary.Collapse

/-!
# Transfer the generic estimate to all finite families
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

/-- The factor on the generic estimate is at most an absolute
constant times one plus the binary logarithm, even with repeated sites. -/
theorem transfer : ∃ K : ℕ, 0 < K ∧
    ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ G : ℕ, 1 ≤ G → GenericCost (Fintype.card α) G →
    ∀ L : α → Site R3, (features L).Finite ∧
      (features L).ncard ≤ K * transferCost (Fintype.card α) G := by
  obtain ⟨d,pos,use⟩ := fixed_allowance
  refine ⟨d^13,by positivity,?_⟩
  intro α _ h G one generic L
  haveI : Nonempty α := Fintype.card_pos_iff.mp h
  obtain ⟨ι,f,p,u,B,dist,size⟩ := collapse L
  haveI : Nonempty ι := Fintype.card_pos_iff.mp p
  have g : GenericCost (Fintype.card ι) G := fun n m => generic n (m.trans u)
  have z := size.trans (reduce (use one (g.near B)) dist)
  refine ⟨finite_features L,?_⟩
  rw [card_features]
  exact z.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ (Nat.log_mono_right u))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _))))

end Voronoi.Arbitrary
