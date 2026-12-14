import Voronoi.Arbitrary.Hubs

/-!
# Summed multiplicity of large ties on the sphere
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {Y : Finset R3} {Z : Rep α → R3} {K : Finset α}

noncomputable def mass (L : α → Site R3) (K : Finset α) (y : R3) :=
  (group L K y).card

theorem mass_le (L : α → Site R3) (K : Finset α) (y : R3) : mass L K y ≤ K.card :=
  Finset.card_le_card group_sub

variable [Nonempty α]

namespace Link

variable (l : Link L x t Z) (c : Allowance (Fintype.card α) d G)

include l in
theorem spoke_count (h : ∀ y ∈ Y, dist y x = t ∧ 3 ≤ mass L K y) :
    ∑ y ∈ Y, mass L K y ≤ 16384 * (Y.card + 2*K.card) := by
  obtain ⟨D⟩ := l.drawing Y
  let R (y : R3) (a : Rep α) := a.1 ∈ group L K y ∧ key L x y a.1 = a
  let A := Short.vertices K
  have spoke (y) (m : y ∈ Y) (a) (g : R y a) : Spoke L x t y a.1 :=
    ⟨(h y m).1,(by decide : 2 ≤ 3).trans ((h y m).2.trans (Finset.card_le_card group_win)),
      group_win g.1⟩
  have cost (y) (_ : y ∈ Y) : mass L K y ≤ (A.filter (R y)).card := by
    refine card_le_card_of_injOn (key L x y) ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨group_sub hi,mem_univ _⟩,hi,rfl⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  refine (Finset.sum_le_sum cost).trans ?_
  rw [← Short.vertices_size K]
  apply Hubs.count (p:=R) D.hub D.place (fun y a => D.arc y a.1)
  · intro y m a _ g
    have path := D.path y m _ (spoke y m a g)
    rw [g.2] at path
    exact path
  · intro y m a _ g z n b _ r yz ab
    exact D.apart _ m _ n _ _ (spoke y m a g) (spoke z n b r) yz (by rwa [g.2,r.2])

include l c in
theorem group_mass (h : ∀ y ∈ Y, dist y x = t ∧ 3 ≤ mass L K y) :
    ∑ y ∈ Y, mass L K y ≤ d^5*K.card := by
  have top : 16384 ≤ d := le_trans (by norm_num [Draw.factor] : 16384 ≤ 2000 * Draw.factor) c.colors
  have p := l.triples c (K:=K) h
  have q : 16384 * (32*d^2+2) ≤ d^5 := by
    calc
      _ ≤ d * (32*d^2+2) := Nat.mul_le_mul_right _ top
      _ ≤ d * d^3 := by
        apply Nat.mul_le_mul_left
        nlinarith only [Nat.mul_le_mul_right (d^2) c.base, show 1 ≤ d^2 from one_le_pow₀ c.pos]
      _ ≤ d^5 := by rw [← pow_succ']; exact Nat.pow_le_pow_right c.pos (by decide)
  refine (l.spoke_count h).trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_right p _)).trans ?_)
  rw [← add_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ q

include l in
theorem full_count
    (h : ∀ y ∈ Y, dist y x = t ∧ 3 ≤ mult L y ∧ winners L y = winners L x) :
    Y.card ≤ 16 := by
  by_cases ne : Y.Nonempty
  · obtain ⟨y,m⟩ := ne
    obtain ⟨_,u,f⟩ := h _ m
    unfold mult at u
    rw [f] at u
    obtain ⟨U,sub,k⟩ := exists_subset_card_eq u
    exact l.fixed_triple k fun z hz => ⟨(h z hz).1,by rw [(h z hz).2.2]; exact sub⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end Link

/-- Count a tie of three or more winners with at least two in K
when its full set is either contained in K or the entire center set. -/
def High (L : α → Site R3) (x : R3) (t : ℝ) (K : Finset α) (y : R3) :=
  dist y x = t ∧ 3 ≤ mult L y ∧ 2 ≤ mass L K y ∧
    (3 ≤ mass L K y ∨ winners L y = winners L x)

theorem Link.high_mass (l : Link L x t Z) (c : Allowance (Fintype.card α) d G)
    (h : ∀ y ∈ Y, High L x t K y) :
    ∑ y ∈ Y, mass L K y ≤ d^6*K.card := by
  let P (y) := 3 ≤ mass L K y
  have a : ∑ y ∈ Y.filter P, mass L K y ≤ d^5*K.card :=
    l.group_mass c fun y m => ⟨(h _ (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  have b : (Y.filter fun y => ¬ P y).card ≤ 2*d := by
    refine le_trans (l.full_count ?_) (by have := c.base; omega)
    intro y m
    obtain ⟨u,n⟩ := mem_filter.mp m
    obtain ⟨f,g,_,r⟩ := h _ u
    exact ⟨f,g,r.resolve_left n⟩
  have e : d^5 + 2*d ≤ d^6 := by
    have u : d ≤ d^5 := by simpa using Nat.pow_le_pow_right c.pos (by decide : 1 ≤ 5)
    have v := Nat.mul_le_mul_right (d^5) c.base
    nlinarith only [u,v]
  rw [← sum_filter_add_sum_filter_not Y P]
  refine (Nat.add_le_add a ((sum_flat (fun _ _ => mass_le L K _)).trans
    (Nat.mul_le_mul_right _ b))).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ e

theorem Link.high_list (l : Link L x t Z) (c : Allowance (Fintype.card α) d G) (K : Finset α) :
    ∃ Y : Finset R3, (Y : Set R3) = {y | High L x t K y} ∧
      ∑ y ∈ Y, mass L K y ≤ d^6*K.card :=
  list_by_mass (fun _ m => lt_of_lt_of_le (by decide) (show High L x t K _ from m).2.2.1)
    (fun _ g => l.high_mass c (fun _ a => g a))

end Voronoi.Arbitrary
