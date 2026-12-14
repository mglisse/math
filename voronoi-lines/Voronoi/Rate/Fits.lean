import Voronoi.Rate.Growth
import Voronoi.Exponent.GeometricTests

/-!
# Uniform cost of a family of programs
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count Exponent.Budget
open scoped Classical

variable {P Q T : ℕ → Sample R3 → Prop} {b l m : ℕ → ℕ} {u K δ : ℝ} {q : ℕ}

/-- The parameter q controls the excluded graph. Only polynomially many
steps can be paid. The full depth has constant cost per subdivision
level, independently of q. Codes and free branching allow a factor of
two to the depth of a subdivision. -/
def Fits (P : ℕ → Sample R3 → Prop) : Prop :=
  ∃ (b a : ℕ → ℕ) (h D : ℕ), Poly b ∧ Expo a ∧ 0 < D ∧
  ∀ q u, 0 < u → ∀ S, P q S →
    S.Pays q (b q) u (h*(depth u+1)) (2^depth u * a q) D

namespace Fits

theorem normalize (s : Fits Q) (sub : ∀ q S, P q S → Represents (Q q) S) :
    Fits P := by
  obtain ⟨b,a,h,D,p,e,d,w⟩ := s
  exact ⟨b,a,h,D,p,e,d,fun q u pu S g => Solved.apply_rep (w q u pu) (sub q S g)⟩

theorem mono (s : Fits Q) (sub : ∀ q S, P q S → Q q S) :
    Fits P := s.normalize (fun q S h => represents (sub q S h))

theorem either (s : Fits P) (t : Fits Q) : Fits (fun q S => P q S ∨ Q q S) := by
  obtain ⟨b,a,h,D,p,e,d,w⟩ := s
  obtain ⟨c,l,k,F,r,f,g,z⟩ := t
  refine ⟨_,_,h+k,D+F,p.add r,e.add f,by omega,?_⟩
  intro q u pu S a
  rw [Nat.add_mul,Nat.mul_add (2^depth u)]
  rcases a with x|x
  · exact S.pays_grow (w q u pu S x) (by omega) (by omega) (by omega) (by omega)
  · exact S.pays_grow (z q u pu S x) (by omega) (by omega) (by omega) (by omega)

theorem single (small : ∀ q S, P q S → ∀ i ∈ S.M, ∀ j ∈ S.M, j = i) : Fits P := by
  refine ⟨_,_,1,1,Poly.const 0,Expo.const 1,by decide,?_⟩
  intro q u pu S p
  rcases S.M.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact HasProgram.empty fun _ _ z => by
      have m := (mem_occurrences.mp z).1
      simp [h] at m
  exact (HasProgram.single (S.cap i hi) (small q S p i hi)).grow
    (by simp) (Nat.one_le_iff_ne_zero.mpr (by have := levels_pos S.n; positivity))
    le_rfl le_rfl le_rfl

theorem partition (next : Fits Q) (cost : Expo m)
    (split : ∀ q S, P q S → ∃ (β : Type) (f : Finset S.label → β),
      (S.M.image f).card ≤ m q*levels S.n ∧ ∀ i ∈ S.M, Represents (Q q) (S.piece f i)) :
    Fits P := by
  obtain ⟨b,a,h,D,p,e,d,t⟩ := next
  refine ⟨b,_,1+h,D,p,e.add cost,d,?_⟩
  intro q u pu S s
  obtain ⟨β,f,c,plan⟩ := split q S s
  have size := Nat.le_mul_of_pos_left (m q) (by positivity : 0 < 2^depth u)
  have he : 1+h*(depth u+1) ≤ (1+h)*(depth u+1) := by rw [Nat.add_mul]; omega
  have le : 2^depth u*a q + m q ≤ 2^depth u*(a q+m q) := by rw [Nat.mul_add]; omega
  refine S.pays_grow (b:=b q) (D:=D) (a:=2^depth u*a q + m q) ?_ le_rfl he le le_rfl
  refine HasProgram.partition f
    (c.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) ?_
  intro i hi
  exact (S.piece f i).pays_grow (Solved.apply_rep (t q u pu) (plan i hi))
    le_rfl le_rfl (Nat.le_add_right _ _) le_rfl

theorem fixed_partition (next : Fits Q) (cost : Expo m)
    (split : ∀ q S, P q S → ∃ (β : Type) (f : Finset S.label → β),
      (S.M.image f).card ≤ m q ∧ ∀ i ∈ S.M, Represents (Q q) (S.piece f i)) :
    Fits P := by
  refine next.partition cost ?_
  intro q S s
  obtain ⟨β,f,c,plan⟩ := split q S s
  exact ⟨β,f,c.trans (Nat.le_mul_of_pos_right _ (levels_pos S.n)),plan⟩

theorem dichotomy (yes : Fits Q) (no : Fits T)
    (test : ∀ q S, P q S → ∃ f : Finset S.label → Bool,
      ∀ i ∈ S.M, Q q (S.piece f i) ∨ T q (S.piece f i)) : Fits P := by
  refine (yes.either no).fixed_partition (Expo.const 2) ?_
  intro q S p
  obtain ⟨f,t⟩ := test q S p
  exact ⟨Bool,f,(card_le_univ _).trans (by decide),fun i hi => represents (t i hi)⟩

end Fits


end Voronoi.Rate
