import Voronoi.Rulings.Exact

/-!
# A transfer linear in both allowances
-/

namespace Voronoi.Rulings

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Easy
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α] {L : α → Site R3}
variable {M : Finset (Finset α)} {X : Finset α → R3} {c : α → Fin 4}
variable {r n d q k m : ℕ} {f g : ℕ → ℕ}

omit [LinearOrder α] in
theorem records (v : QuartetCost (Fintype.card α) q) (e : q ≤ m) (F : α → Site R3) :
    Germ.Records F m := by
  intro β _ _ f p u M X c t l
  exact (v p (Fintype.card_le_of_injective f f.injective) _ u M X c t l).trans (Nat.mul_le_mul e
    ((support_bound (M:=M) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])))

theorem transfer :
    ∃ K : ℕ, 0 < K ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ d q : ℕ, TripleCost L.card d → QuartetCost L.card q →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        K * (d+q+1) * L.card^2 := by
  obtain ⟨K,p,h⟩ := generic
  obtain ⟨B,b,r⟩ := Germ.local_transfer
  refine ⟨B*K*512,by positivity,?_⟩
  intro L l m d q g v
  choose F a using fun i : L => Lines.realization (m i.val i.property)
  have gen : GenericCost (Fintype.card ↥L) (K*(1+512*(d+q))) := by
    rw [Fintype.card_coe]
    exact h _ _ _ g v
  have one : 1 ≤ K*(1+512*(d+q)) := Nat.mul_pos p (by omega)
  have enough : q ≤ K*(1+512*(d+q)) := (show q ≤ 1+512*(d+q) by omega).trans
    (Nat.le_mul_of_pos_left _ p)
  have paid : Germ.Records F (K*(1+512*(d+q))) := records (show QuartetCost (Fintype.card ↥L) q by rwa [Fintype.card_coe]) enough F
  obtain ⟨x,y,z,t⟩ := r L l F a _ one (gen.near F) paid
  have q₀ : 1+512*(d+q) ≤ 512*(d+q+1) := by omega
  exact ⟨x,y,z,t.trans ((Nat.mul_le_mul_left B
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K q₀))).trans_eq (by ring))⟩

open Repetition Agreement

theorem absorb_input (a : Bound (r+1) f) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * steps r n := by
  obtain ⟨C,v⟩ := Recursive.linear_bound a
  refine ⟨2*C+1,by omega,?_⟩
  intro n p
  have h : 0 < steps r n := by
    cases r with
    | zero => exact p
    | succ r => rw [steps_succ]; exact Nat.succ_pos _
  exact (v n).trans ((Nat.mul_le_mul_left C (show steps r n + 1 ≤ 2*steps r n by omega)).trans
    ((le_of_eq (by ring : C*(2*steps r n) = 2*C*steps r n)).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))))

end
end Voronoi.Rulings
