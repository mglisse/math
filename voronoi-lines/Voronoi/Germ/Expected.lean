import Voronoi.Germ.Facts
import Voronoi.Germ.Chance

/-!
# Many disjoint records in expectation, even with repeated feet
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Arbitrary.Draw

variable [Fintype α] {P : Finset α}

theorem Group.singleton (h : Group L (winners L x) P x) (q : Fan.Core L x) :
    ∃ k ∈ P, Alone L (winners L x) x k := by
  by_contra! u
  have r : P ⊆ repeated L x :=
    fun i m => mem_sdiff.mpr ⟨h.sub m,fun a => u i m (mem_filter.mp a).2⟩
  have a : P.card ≤ loadAt L x := Finset.card_le_card r
  have z : 15*mult L x < 16*P.card := h.big
  have e := q.2.2.1
  omega

theorem Group.low (h : Group L (winners L x) P x) (q : Fan.Core L x)
    (m : k ∈ P) (l : b ≤ (winners L x \ P).card) :
    mult L x + (3*(P ∩ repeated L x).card*7 + 2*width b) ≤ (P.erase k).card*7 := by
  have u := card_erase_of_mem m
  have a : 15*mult L x < 16*P.card := h.big
  have z : 16*(winners L x \ P).card < mult L x := (h.others q.1.2).2
  have v : (P ∩ repeated L x).card ≤ loadAt L x := card_le_card inter_subset_right
  have e := q.2.2.1
  have big := q.2.1
  unfold width
  omega

def earned (L : α → Site R3) (x : R3) (f : α → Color b) :=
  (best L x (kept Finset.univ f)).card

theorem Group.expected (h : Group L (winners L x) P x) (q : Fan.Core L x)
    (l : b ≤ (winners L x \ P).card) :
    mult L x * (alone (winners L x \ P) b).card ≤
      3 * (∑ f ∈ alone (winners L x \ P) b, earned L x f) * width b := by
  obtain ⟨k,m,g⟩ := h.singleton q
  have s : 2 ≤ P.card := by
    have a : 15*mult L x < 16*P.card := h.big
    have big := q.2.1
    omega
  obtain ⟨t,r⟩ := order_exists (sub_ties (exact_winners _ _).tied h.sub)
    h.follows m (fun j u => g j (h.sub u)) s
  let T := winners L x \ P
  let C := alone T b
  let H := P.erase k
  let R := P ∩ repeated L x
  have a (f : α → Color b) (e : f ∈ C) :
      (kept H f).card ≤ 3*earned L x f + 3*(kept R f).card + 2 := by
    have u : (kept Finset.univ f ∩ T).card = 1 := by
      rw [intersect (subset_univ _)]
      exact (mem_filter.mp e).2
    have z := best_bound h r u
    rw [intersect (subset_univ _),intersect (subset_univ _)] at z
    exact z
  have z := Finset.sum_le_sum a
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum,
    ← Finset.mul_sum] at z
  have d : Disjoint T P := Finset.sdiff_disjoint
  have f : (∑ f ∈ C, (kept H f).card) * width b = H.card*(C.card*7) :=
    independent (d.mono_right (erase_subset _ _))
  have u : (∑ f ∈ C, (kept R f).card) * width b = R.card*(C.card*7) :=
    independent (d.mono_right inter_subset_left)
  have size := Nat.mul_le_mul_right (width b) z
  rw [f,add_mul,add_mul,mul_assoc 3,mul_assoc 3,u] at size
  have p : mult L x + (3*R.card*7 + 2*width b) ≤ H.card*7 := h.low q m l
  change mult L x * C.card ≤ 3 * (∑ f ∈ C, earned L x f) * width b
  linarith only [size,Nat.mul_le_mul_right C.card p]

theorem Group.yield_bound (h : Group L (winners L x) P x) (q : Fan.Core L x)
    (l : b ≤ (winners L x \ P).card) (u : (winners L x \ P).card < 2*b) :
    mult L x * (all α b).card ≤
      234 * (∑ f ∈ all α b, earned L x f) * width b := by
  have a : (∑ f ∈ alone (winners L x \ P) b, earned L x f) ≤ ∑ f ∈ all α b, earned L x f :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  refine (Nat.mul_le_mul_left (mult L x) (single_chance l u)).trans ?_
  rw [mul_left_comm]
  exact ((Nat.mul_le_mul_left 78 (h.expected q l)).trans
    (Nat.mul_le_mul_left 78 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)))).trans_eq (by ring)

end
end Voronoi.Germ
