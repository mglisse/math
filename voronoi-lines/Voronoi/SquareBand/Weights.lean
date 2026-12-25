import Voronoi.SquareBand.Charge

/-!
# An independent set of square ranges for each pair
-/

namespace Voronoi.SquareBand

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}
variable {α : Type} [LinearOrder α] {F : Finset (Finset α)}
variable {r : Finset α → ℕ} {u : α × α → Finset ℝ} {a : ℝ}

/-- For each pair e, cover the ratios of all its incident marks by
the ranges [a,2a²] indexed by a ∈ u e. -/
def Covered (F : Finset (Finset α)) (q : Finset α → ℝ) (u : α × α → Finset ℝ) :=
  ∀ i ∈ F, ∀ e ∈ two i, ∃ a ∈ u e, 1 ≤ a ∧ a ≤ q i ∧ q i ≤ 2*a^2

theorem Covered.one {q : Finset α → ℝ} (p : Covered F q u) {i : Finset α}
    (m : i ∈ F) (s : 1 < i.card) : 1 ≤ q i := by
  obtain ⟨x,l,y,w,v⟩ := one_lt_card.mp s
  have t : (two i).Nonempty := by
    rcases v.lt_or_gt with t|t
    · exact ⟨(x,y),mem_two.mpr ⟨l,w,t⟩⟩
    exact ⟨(y,x),mem_two.mpr ⟨w,l,t⟩⟩
  obtain ⟨e,b⟩ := t
  obtain ⟨_,_,a,h,_⟩ := p _ m _ b
  exact a.trans h

theorem Covered.pay {q : Finset α → ℝ} (p : Covered F q u)
    (test : ∀ j, (F.filter (fun i => band (q i) = j)).card ≤
      (support (F.filter (fun i => band (q i) = j))).card * n) :
    F.card ≤ (∑ e ∈ support F, (u e).card)*(3*n) := by
  have h (i) (m : i ∈ F) (e) (b : e ∈ two i) : band (q i) ∈ bands (u e) := by
    obtain ⟨a,t,l,v,s⟩ := p _ m _ b
    exact mem_biUnion.mpr ⟨a,t,window l v s⟩
  refine (charge (u:=bands ∘ u) (r:=band ∘ q) h test).trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Finset.sum_mul]
  exact sum_le_sum (fun e _ => few (u e))

theorem enlarge (j n : ℕ) :
    3*2^((logStar n+2)^j) ≤ 2^((logStar n+2)^(j+2)) := by
  have a : 1 ≤ (logStar n+2)^j := one_le_pow₀ (by omega)
  have b : 4 ≤ (logStar n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ logStar n+2) 2
  rw [pow_add]
  refine (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans ?_
  rw [← pow_add]
  exact power_le (by nlinarith only [a,b])

end
end Voronoi.SquareBand
