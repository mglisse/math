import Voronoi.Arbitrary.Quartets
import Voronoi.Arbitrary.Sampling

/-!
# A common allowance and sums over arbitrary finite subsets
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

variable {G : ℕ}

/-- Only the factor G in the generic bound G r² depends on the argument
for generic lines. All sphere and sampling constants fit in a fixed d. -/
structure Allowance (L : α → Site R3) (d G : ℕ) : Prop where
  base : 100 ≤ d
  colors : 2000 * Draw.factor ≤ d
  tags : Tags d
  sphere : 4*(8*2)^3 ≤ d
  one : 1 ≤ G
  generic : NearCost L G

theorem fixed_allowance : ∃ d : ℕ, 0 < d ∧
    ∀ {α : Type} {L : α → Site R3} {G : ℕ}, 1 ≤ G → NearCost L G → Allowance L d G := by
  obtain ⟨m,_,tags⟩ := tags_exist
  refine ⟨100 + 2000*Draw.factor + m + 4*(8*2)^3,by omega,?_⟩
  exact fun one generic =>
    ⟨by omega,by omega,tags.mono (by omega),by omega,one,generic⟩

theorem Allowance.pos (h : Allowance L d G) : 0 < d := lt_of_lt_of_le (by decide) h.base

theorem Allowance.sample (h : Allowance L d G) (l : m ≤ 2000) : m*Draw.factor ≤ d :=
  (Nat.mul_le_mul_right _ l).trans h.colors

/-- Only the noncontinuing points need a logarithmic sum. -/
def transferCost (n G : ℕ) := (Nat.log 2 n + 1) * (G * n^2)

theorem cost_le (n G : ℕ) : G*n^2 ≤ transferCost n G :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem Allowance.square [Fintype α] (h : Allowance L d G) :
    (Fintype.card α)^2 ≤ transferCost (Fintype.card α) G :=
  (Nat.le_mul_of_pos_left _ h.one).trans (cost_le _ G)

theorem split_count {A : Finset α} {P Q : α → Prop}
    (plan : ∀ i ∈ A, P i ∨ Q i)
    (left : ∀ B ⊆ A, (∀ i ∈ B, P i) → B.card ≤ m)
    (right : ∀ B ⊆ A, (∀ i ∈ B, Q i) → B.card ≤ n) : A.card ≤ m+n := by
  rw [← card_filter_add_card_filter_not (s:=A) P]
  exact Nat.add_le_add (left _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2)
    (right _ (filter_subset _ _) fun i h =>
      (plan _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)

theorem finite_by_card {W : Set α} (g : ∀ A : Finset α, ↑A ⊆ W → A.card ≤ m) : W.Finite := by
  by_contra f
  obtain ⟨A,a,b⟩ := Set.Infinite.exists_subset_card_eq f (m+1)
  exact (by omega : ¬ A.card ≤ m) (g A a)

theorem card_le_mass {A : Finset α} {mass : α → ℕ} (p : ∀ i ∈ A, 0 < mass i) :
    A.card ≤ ∑ i ∈ A, mass i := by
  have g : ∀ i ∈ A, 1 ≤ mass i := p
  simpa using Finset.sum_le_sum g

theorem list_by_mass {W : Set α} {mass : α → ℕ}
    (p : ∀ i ∈ W, 0 < mass i) (g : ∀ A : Finset α, ↑A ⊆ W → ∑ i ∈ A, mass i ≤ m) :
    ∃ A : Finset α, (A : Set α) = W ∧ ∑ i ∈ A, mass i ≤ m := by
  have f := finite_by_card (W:=W) (m:=m)
    (fun A h => (card_le_mass (fun i a => p i (h a))).trans (g A h))
  exact ⟨f.toFinset,f.coe_toFinset,g _ f.coe_toFinset.subset⟩

theorem twice_mass {A : Finset α} {mass : α → ℕ} (h : ∀ i ∈ A, mass i < 2*b)
    (g : A.card*b ≤ m) : ∑ i ∈ A, mass i ≤ 2*m := by
  exact (sum_flat (fun i hi => (h i hi).le)).trans
    ((le_of_eq (by ring : A.card * (2*b) = 2*(A.card*b))).trans (Nat.mul_le_mul_left 2 g))

/-- If the bin starting at b costs at most n/b, the total costs at
most 2n. We keep the entire calculation integral. -/
theorem geometric_bins {A : Finset α} {size : α → ℕ} {h : ℕ}
    (range : ∀ i ∈ A, 0 < size i ∧ size i ≤ h)
    (bound : ∀ b : ℕ, 0 < b → b ≤ h → ∀ B ⊆ A,
      (∀ i ∈ B, b ≤ size i ∧ size i < 2*b) → B.card * b ≤ n) :
    A.card ≤ 2*n := by
  have g (k : ℕ) : ∀ b : ℕ, 0 < b → h < b*2^k →
      ∀ B ⊆ A, (∀ i ∈ B, b ≤ size i) → B.card*b ≤ 2*n := by
    induction k with
    | zero =>
      intro b _ upper B sub lo
      rw [pow_zero,mul_one] at upper
      have z : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i m =>
        (upper.not_ge ((lo i m).trans (range i (sub m)).2))
      simp [z]
    | succ k ih =>
      intro b p upper B sub lo
      by_cases existsB : B.Nonempty
      · obtain ⟨i,m⟩ := existsB
        let P (i) := size i < 2*b
        have first := bound b p ((lo i m).trans (range i (sub m)).2)
          (B.filter P) ((filter_subset _ _).trans sub)
          fun j u => ⟨lo j (mem_filter.mp u).1,(mem_filter.mp u).2⟩
        have rest := ih (2*b) (by omega)
          (upper.trans_eq (by ring)) (B.filter fun i => ¬ P i)
          ((filter_subset _ _).trans sub) fun _ u => le_of_not_gt (mem_filter.mp u).2
        rw [← card_filter_add_card_filter_not (s:=B) P]
        nlinarith only [first,rest]
      · simp [Finset.not_nonempty_iff_eq_empty.mp existsB]
  simpa only [mul_one] using g h 1 (by decide) (by simpa using Nat.lt_two_pow_self (n:=h))
    A (by rfl) (fun i m => (range i m).1)

end Voronoi.Arbitrary
