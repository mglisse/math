import Voronoi.Arbitrary.Patterns

/-!
# A uniform lower bound on the number of successful colorings
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Draw

/-- All assignments to a specified triple and at most one other survivor
are allowed to depend on the object being sampled. -/
def Test (T : Finset α) (q : ℕ) (P : (α → Color b) → Prop) :=
  ∃ S : Finset α, 3 ≤ S.card ∧ T.card ≤ 2*S.card ∧
    ∀ U ⊆ S, U.card = 3 → ∃ R ⊆ T, R.card = 3+q ∧
      ∃ role, ∀ f, Pattern T R role f → P f ∧ zeros T f = U

theorem test_three {P : (α → Color b) → Prop} (sub : S ⊆ T)
    (l : 3 ≤ S.card) (h : T.card ≤ 2*S.card)
    (win : ∀ U ⊆ S, U.card = 3 → ∀ f, kept T f = U → P f) :
    Test T 0 P := by
  refine ⟨S,l,h,?_⟩
  intro U m n
  exact ⟨U,m.trans sub,n,fun _ => 0,fun f p =>
    ⟨win _ m n f p.1,by simpa using p.zeros_eq⟩⟩

theorem test_four {P : (α → Color b) → Prop} (sub : S ⊆ T)
    (l : 3 ≤ S.card) (h : T.card ≤ 2*S.card)
    (win : ∀ U ⊆ S, U.card = 3 → ∃ i ∈ T, i ∉ U ∧ ∃ u : Fin 7, u ≠ 0 ∧
      ∀ f, Pattern T (insert i U) (fourth i u) f → P f) :
    Test T 1 P := by
  refine ⟨S,l,h,?_⟩
  intro U m n
  obtain ⟨i,hi,k,u,e,g⟩ := win U m n
  exact ⟨insert i U,insert_subset hi (m.trans sub),by rw [card_insert_of_notMem k,n],
    fourth i u,fun f p => ⟨g f p,p.zeros_fourth k e⟩⟩

theorem choices (l : 3 ≤ S.card) (h : b ≤ 2*S.card) :
    b^3 ≤ 1296*(S.powersetCard 3).card := by
  have g : b^3 ≤ (6*(S.card-2)) * (6*(S.card-1)) * (6*S.card) := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rw [card_powersetCard]
  refine g.trans_eq ?_
  have e := Nat.descFactorial_eq_factorial_mul_choose S.card 3
  norm_num [Nat.descFactorial,Nat.factorial] at e
  rw [show (1296:ℕ) = 216*6 by decide,mul_assoc 216,← e]
  ring

def factor : ℕ := 2 * 1296 * 39^4

variable [Fintype α] {q : ℕ} {P : (α → Color b) → Prop}

theorem Test.chance (test : Test T q P) (l : q ≤ 1) (pos : 0 < b)
    (lo : b ≤ T.card) (hi : T.card < 2*b) :
    (all α b).card ≤ ((all α b).filter P).card * factor * b^q := by
  obtain ⟨S,sm,h,g⟩ := test
  let A := (all α b).filter P
  let M := S.powersetCard 3
  have one (U) (hu : U ∈ M) : (all α b).card ≤
      2 * (A.filter fun f => zeros T f = U).card * width b^(3+q) := by
    obtain ⟨sub,n⟩ := mem_powersetCard.mp hu
    obtain ⟨R,a,c,u,w⟩ := g U sub n
    let Q := fun f => P f ∧ zeros T f = U
    have p := prescribe (P:=Q) hi a u w
    rw [c] at p
    have f : (A.filter fun f => zeros T f = U) =
        ((all α b).filter Q) := by
      ext
      simp only [Q,A,mem_filter,and_assoc]
    rw [f]
    convert p using 1
    congr 4
  have sum : M.card * (all α b).card ≤
      2 * A.card * width b^(3+q) := by
    have e := Finset.sum_le_sum one
    rw [sum_const,smul_eq_mul,← sum_mul,← Finset.mul_sum,
      Finset.sum_card_fiberwise_eq_card_filter] at e
    exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (card_filter_le _ _)))
  have width_bound : width b^(3+q) ≤ 39^4 * b^(3+q) := by
    have w : width b ≤ 39*b := by unfold width; omega
    refine (Nat.pow_le_pow_left w _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 3)
  calc
    _ ≤ 1296 * M.card * (all α b).card :=
      Nat.mul_le_mul_right _ (choices sm (lo.trans h))
    _ ≤ 1296 * (2 * A.card * width b^(3+q)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ sum
    _ ≤ 1296 * (2 * A.card * (39^4 * b^(3+q))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ width_bound)
    _ = _ := by unfold factor A; rw [pow_add]; ring

end Draw

end Voronoi.Arbitrary
