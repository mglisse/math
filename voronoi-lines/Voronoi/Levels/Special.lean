import Voronoi.Levels.Collect
import Voronoi.Levels.Shared

/-!
# The cost of small minima and repeated projections
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {W P : Finset R3}

def Cheap (L : α → Site R3) (x : R3) :=
  (Mark L x ∧ mult L x ≤ 3 * loadAt L x) ∨ (Listed L x ∧ mult L x < 12)

theorem Cheap.listed (h : Cheap L x) : Listed L x := h.elim (fun q => .inr q.1) And.left

theorem cheap_zero (h : ZeroTie L x) : Cheap L x :=
  .inl ⟨.inl h,by rw [h.count]; omega⟩

theorem cheap_or_rich (h : Listed L x) : Cheap L x ∨ Rich L (winners L x) x ∧ 12 ≤ mult L x := by
  by_cases a : 12 ≤ mult L x
  · by_cases s : Rich L (winners L x) x
    · exact .inr ⟨s,a⟩
    · have m := h.resolve_left (fun b => s b.1)
      exact .inl (.inl ⟨m,m.poor s⟩)
  · exact .inl (.inr ⟨h,lt_of_not_ge a⟩)

theorem bad_count (c : Allowance (Fintype.card α) d G) (h : ∀ x ∈ W, Bad L x) :
    W.card ≤ 2 * (d * (G * (Fintype.card α)^2)) := by
  have g (x) (m : x ∈ W) : 0 < mult L x ∧ mult L x ≤ Fintype.card α :=
    ⟨lt_of_lt_of_le (by decide) (h x m).1.three,mult_bound _ _⟩
  apply geometric_bins g
  intro b p l A sub f
  have a := Finset.sum_le_sum (s:=A) fun x m => (f x m).1
  rw [sum_const,smul_eq_mul] at a
  exact a.trans (bad_bin c p l (fun x m => h _ (sub m)) f)

theorem listed_count (c : Allowance (Fintype.card α) d G) (lines : Distinct L)
    (h : ∀ x ∈ P, Listed L x) :
    P.card ≤ d^2 * (G * (Fintype.card α)^2) := by
  have q : P.card ≤ 2 * (d * (G * (Fintype.card α)^2)) + 3 * (Fintype.card α)^2 := by
    refine split_count (P:=Bad L) (Q:=Mark L) h
      (fun _ _ g => bad_count c g) ?_
    intro Y _ g
    exact (card_le_mass (fun _ m => (g _ m).positive)).trans (mark_weight lines g)
  have e := Nat.le_mul_of_pos_left ((Fintype.card α)^2) c.one
  have u : 2*d + 3 ≤ d^2 := by nlinarith only [c.base]
  exact q.trans ((Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 3 e)).trans
    ((le_of_eq (by ring : _ = (2*d+3)*(G * (Fintype.card α)^2))).trans
      (Nat.mul_le_mul_right _ u)))

theorem cheap_weight (c : Allowance (Fintype.card α) d G) (lines : Distinct L)
    (h : ∀ x ∈ W, Cheap L x) : ∑ x ∈ W, mult L x ≤ d^3 * (G * (Fintype.card α)^2) := by
  let E := W.filter (Mark L)
  have u := mark_weight (A:=E) lines (fun _ m => (mem_filter.mp m).2)
  have v : ∑ x ∈ W, mult L x ≤ W.card * 12 + 3 * ∑ x ∈ E, loadAt L x := by
    have g (x) (m : x ∈ W) : mult L x ≤ 12 + 3*(if Mark L x then loadAt L x else 0) := by
      rcases h _ m with a|b
      · rw [if_pos a.1]
        exact a.2.trans (Nat.le_add_left _ _)
      · exact b.2.le.trans (Nat.le_add_right _ _)
    have i := Finset.sum_le_sum g
    rw [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum,← Finset.sum_filter] at i
    exact i
  have p := listed_count c lines (fun x m => (h x m).listed)
  have l := u.trans (Nat.mul_le_mul_left 3
    (Nat.le_mul_of_pos_left ((Fintype.card α)^2) c.one))
  have a : d^2 * 12 + 3 * 3 ≤ d^3 := by
    nlinarith only [c.base,Nat.mul_le_mul_right (d^2) c.base,show 1 ≤ d^2 from one_le_pow₀ c.pos]
  exact v.trans ((Nat.add_le_add (Nat.mul_le_mul_right 12 p)
    (Nat.mul_le_mul_left 3 l)).trans ((le_of_eq (by ring :
      _ = (d^2*12+3*3) * (G * (Fintype.card α)^2))).trans (Nat.mul_le_mul_right _ a)))

end Voronoi.Levels
