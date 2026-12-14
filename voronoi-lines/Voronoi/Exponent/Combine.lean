import Voronoi.Exponent.Samples

/-!
# Combining geometric reductions

The cost of graph tests is additive along a path. A partition into
logarithmically many parts is free of paid steps. At a spatial or
ordered stage the cost b is fixed before the choice of u.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Budget
open scoped Classical

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Sample E → Prop} {q m b h a D c l J k R : ℕ} {u K : ℝ}

namespace Sample

theorem continue_on {S : Sample E} {f : Finset S.label → F}
    {p : Hierarchy (Finset S.label) F (branch S.n u J) (factor S.n u)}
    {κ : Type} (adapted : Budget.Adapted p S.M f h)
    (r : Program univ (occurrences S.M) p.traces κ q h (l*levels S.n) (branch S.n u J) R b)
    (cost : R ≤ m*levels S.n)
    (next : ∀ i ∈ S.M, (S.piece f i).Pays q c u k a D) :
    S.Pays q (b+c) u (h+k) (l+a+m) (J+D) := by
  have wide : branch S.n u J ≤ branch S.n u (J+D) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right J D))) 1
  have many := cost.trans (Nat.mul_le_mul_right (levels S.n) (Nat.le_add_left m (l+a)))
  let t := r.grow wide many le_rfl le_rfl
  have finish (i) (hi : i ∈ S.M) :
      HasProgram univ (occurrences (fiber S.M f i)) q k (a*levels S.n) (branch S.n u (J+D))
        ((l+a+m)*levels S.n) c :=
    (next i hi).grow le_rfl le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_left D J))) 1)
      (Nat.mul_le_mul_right _ (by omega)) le_rfl
  have whole := HasProgram.hierarchy adapted t finish
  exact whole.grow le_rfl (by rw [Nat.add_mul,Nat.add_mul]; omega) le_rfl le_rfl le_rfl

end Sample

namespace Solved

theorem partition (next : Solved Q q) (m : ℕ)
    (split : ∀ S, P S → ∃ (β : Type) (f : Finset S.label → β),
      (S.M.image f).card ≤ m*levels S.n ∧ ∀ i ∈ S.M, Represents Q (S.piece f i)) :
    Solved P q := by
  obtain ⟨b,t⟩ := next
  refine ⟨b,?_⟩
  intro u pu
  obtain ⟨h,a,D,d,solve⟩ := t u pu
  refine ⟨1+h,a+m,D,d,?_⟩
  intro S s
  obtain ⟨β,f,c,plan⟩ := split S s
  refine HasProgram.partition f
    (c.trans (Nat.mul_le_mul_right _ (Nat.le_add_left m a))) ?_
  intro i hi
  exact (S.piece f i).pays_grow (apply_rep solve (plan i hi))
    le_rfl le_rfl (Nat.le_add_right a m) le_rfl

theorem fixed_partition (next : Solved Q q) (m : ℕ)
    (split : ∀ S, P S → ∃ (β : Type) (f : Finset S.label → β),
      (S.M.image f).card ≤ m ∧ ∀ i ∈ S.M, Represents Q (S.piece f i)) :
    Solved P q := by
  refine next.partition m ?_
  intro S s
  obtain ⟨β,f,c,plan⟩ := split S s
  exact ⟨β,f,c.trans (Nat.le_mul_of_pos_right _ (levels_pos S.n)),plan⟩

theorem dichotomy {W : Sample E → Prop} (yes : Solved Q q) (no : Solved W q)
    (test : ∀ S, P S → ∃ f : Finset S.label → Bool,
      ∀ i ∈ S.M, Q (S.piece f i) ∨ W (S.piece f i)) : Solved P q := by
  refine (yes.either no).fixed_partition 2 ?_
  intro S p
  obtain ⟨f,t⟩ := test S p
  exact ⟨Bool,f,(card_le_univ _).trans (by decide),fun i hi => represents (t i hi)⟩

theorem spatial [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (next : Solved Q q) (pk : 0 < K) (b l : ℕ)
    (plan : ∀ S, P S → ∃ f : Finset S.label → F,
      (∀ i ∈ S.M, ∀ w : Annuli b K,
        Sparse univ (w.record (occurrences S.M) f i) q (l*levels S.n)) ∧
      ∀ i ∈ S.M, Represents Q (S.piece f i)) : Solved P q := by
  obtain ⟨J,T,H,g⟩ := Budget.constants F pk.le
  obtain ⟨c,t⟩ := next
  refine ⟨b+c,?_⟩
  intro u pu
  obtain ⟨k,a,D,d,solve⟩ := t u pu
  refine ⟨depth u+k,2^depth u*l+a+((H+1)*T+3),J+D,by omega,?_⟩
  intro S s
  obtain ⟨f,test,child⟩ := plan S s
  obtain ⟨p,adapted,v⟩ := Budget.spatial g S.positive pu f S.size
  obtain ⟨r⟩ := spatial_program v pk adapted (fun _ => filter_subset _ _) test
  rw [← Nat.mul_assoc] at r
  exact Sample.continue_on adapted r (Budget.ordinary _ _ _)
    fun i hi => apply_rep solve (child i hi)

theorem ordered [LinearOrder F] [Nonempty F]
    (next : Solved Q q) (b l : ℕ)
    (plan : ∀ S, P S → ∃ f : Finset S.label → F,
      (∀ w : Blocks F b, Sparse univ (w.record (occurrences S.M) f) q (l*levels S.n)) ∧
      ∀ i ∈ S.M, Represents Q (S.piece f i)) : Solved P q := by
  obtain ⟨c,t⟩ := next
  refine ⟨b+c,?_⟩
  intro u pu
  obtain ⟨k,a,D,d,solve⟩ := t u pu
  refine ⟨depth u+k,2^depth u*l+a+2,1+D,by omega,?_⟩
  intro S s
  obtain ⟨f,test,child⟩ := plan S s
  obtain ⟨p,adapted,v⟩ := Budget.ordered (by decide : 0 < 1) S.positive pu f S.size
  obtain ⟨r⟩ := ordered_program v adapted (fun _ => filter_subset _ _) test
  rw [← Nat.mul_assoc] at r
  exact Sample.continue_on adapted r (Nat.le_mul_of_pos_right 2 (levels_pos _))
    fun i hi => apply_rep solve (child i hi)

theorem single (small : ∀ S, P S → ∀ i ∈ S.M, ∀ j ∈ S.M, j = i) : Solved P q := by
  refine ⟨0,fun u _ => ⟨1,1,1,by decide,?_⟩⟩
  intro S p
  rcases S.M.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact HasProgram.empty fun _ _ z => by
      have m := (mem_occurrences.mp z).1
      simp [h] at m
  exact (HasProgram.single (S.cap i hi) (small S p i hi)).grow le_rfl
    (Nat.le_mul_of_pos_right 1 (levels_pos S.n)) le_rfl le_rfl le_rfl

end Solved
end Voronoi.Exponent.Nearest
