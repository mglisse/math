import Voronoi.Exponent.Roles

/-!
# Reduction of the exponent for exact nearest sets to local programs

The remaining geometric hypothesis is stated as Tests. Its order of
quantifiers allows the codes and the common tree to depend on the
particular line family and on the chosen marks. The constants bounding
the paid steps, depth, and polylogarithmic factors are uniform.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype α] [LinearOrder α]
variable {L : α → Site E} {M : Finset (Finset α)} {k : ℕ}

def Supplied (M : Finset (Finset α)) (q b h m : ℕ) (u C : ℝ) : Prop :=
  ∃ (ν κ : Type) (T : Tree α ν) (D B R : ℕ),
    Allowance (Fintype.card α) m h D R 256 B u C ∧
    ∃ P : Program univ (occurrences M) T κ q h D B R b, P.Finished

def Tests (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ q : ℕ, 0 < q → ∃ b : ℕ, ∀ u : ℝ, 0 < u →
  ∃ (h m : ℕ) (C : ℝ), 1 ≤ C ∧
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
  ∀ (L : α → Site E), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
  ∀ M : Finset (Finset α), Colored L M k → Supplied M q b h m u C

/-- Equation (3) for every finite subfamily of the actual exact winning sets. -/
theorem supported (tests : Tests E) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site E), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ M : Finset (Finset α), Family L M k →
      (M.card:ℝ) ≤ (support M).card * (D*(Fintype.card α:ℝ)^ε) := by
  obtain ⟨q,pq,branch⟩ := mark_bound.{0,0,0} pos
  obtain ⟨b,t⟩ := tests q pq
  obtain ⟨u,pu,loss⟩ := branch b
  obtain ⟨h,m,C,pc,prove⟩ := t u pu
  obtain ⟨D,pd,s⟩ := loss h m C pc
  refine ⟨D,pd,?_⟩
  intro α _ _ n L sk k pk small M f
  obtain ⟨U,sub,large,⟨a⟩⟩ := f.retain sk small
  obtain ⟨ν,κ,T,d,B,R,cost,P,fin⟩ := prove n L sk k pk small U a
  exact s _ n univ (card_univ.le) U M sub T k d B R 256 small large cost
    (P.toPlan fin fun S hs => ⟨subset_univ _,a.size S hs⟩)

/-- The set labels are counted once even when their winning region
has many components. Here k=1 means triples and k=2 means quartets. -/
noncomputable def realized (L : α → Site E) (k : ℕ) :=
  univ.filter fun S : Finset α => S.card = k+2 ∧ ∃ X, Exact L S X

omit [LinearOrder α] in
theorem realized_family (L : α → Site E) (k : ℕ) : Family L (realized L k) k :=
  fun _ hs => (mem_filter.mp hs).2

theorem realized_size (tests : Tests E) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site E), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ((realized L k).card:ℝ) ≤ D*(Fintype.card α:ℝ)^((2:ℝ)+ε) := by
  obtain ⟨D,pd,cost⟩ := supported tests pos
  refine ⟨D,pd,?_⟩
  intro α _ _ n L sk k pk small
  have p : 0 < (Fintype.card α:ℝ) := by exact_mod_cast n
  have b : ((support (realized L k)).card:ℝ) ≤ (Fintype.card α:ℝ)^2 := by
    exact_mod_cast (support_bound (M:=realized L k) (fun S _ => subset_univ S)).trans_eq
      (by rw [card_univ])
  refine (cost n L sk k pk small _ (realized_family L k)).trans
    ((mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_)
  rw [Real.rpow_add p,Real.rpow_two]
  ring

end Voronoi.Exponent.Nearest
