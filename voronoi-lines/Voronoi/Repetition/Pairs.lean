import Voronoi.Repetition.Logarithms
import Voronoi.Short.Marks

/-!
# The iterated logarithm estimate in terms of actual pairs
-/

namespace Voronoi

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

theorem Short.Feasible.support_loglog {a : ℕ} {P : Sample R3 → Prop} (d : Feasible a (fun _ => P)) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α] (n : 1 ≤ Fintype.card α)
    {L : α → Site R3} (sk : Skew L) {k : ℕ} (pk : 1 ≤ k) (cap : k ≤ 2),
    ∀ A : Finset (Finset α), retained P n sk pk cap A →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^a *
        (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨B,f,p,posf,t⟩ := d
  have slow := (Slow.const (256*B)).mul p.fee
  obtain ⟨r,h⟩ := (Repetition.Small.costs slow).bound
  refine ⟨_,r,Repetition.constant_pos (by decide : 0 < 1) a r,?_⟩
  rintro α _ _ n L sk k pk cap A ⟨U,sub,many,s,w⟩
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  let l := levels S.n
  have b := (t l S rfl w).count (posf l) cap s.size
  have small := card_le_card (support_mono sub)
  have bd : A.card ≤ (support A).card*(256*B*fee (f l)*l^a) :=
    many.trans ((Nat.mul_le_mul_left 256 (b.trans (Nat.mul_le_mul_right _ small))).trans_eq
      (by ring))
  apply Repetition.convert_count n
  rw [one_mul,mul_comm _ (support A).card]
  exact bd.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h l)))

theorem Short.Feasible.support_loglog_zero {P : Sample R3 → Prop} (d : Feasible 0 (fun _ => P)) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α] (n : 1 ≤ Fintype.card α)
    {L : α → Site R3} (sk : Skew L) {k : ℕ} (pk : 1 ≤ k) (cap : k ≤ 2),
    ∀ A : Finset (Finset α), retained P n sk pk cap A →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  simpa only [pow_zero,mul_one] using d.support_loglog

end
end Voronoi
