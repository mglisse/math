import Voronoi.Rate.Fits

/-!
# Uniform costs of spatial and ordered subdivision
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

namespace Fits

theorem step {S : Sample R3} {b J D l a h c m : ℕ}
    (r : S.Pays q (b+c) u (depth u+h*(depth u+1)) (2^depth u*l+2^depth u*a+m) (J+D)) :
    S.Pays q (b+c) u ((1+h)*(depth u+1)) (2^depth u*(l+a+m)) (J+D) := by
  refine S.pays_grow r le_rfl (by rw [Nat.add_mul]; omega) ?_ le_rfl
  rw [Nat.mul_add,Nat.mul_add]
  have := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^depth u)
  omega

theorem spatial (next : Fits Q) (pk : 0 < K) (pb : Poly b) (pl : Expo l)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → R3,
      (∀ i ∈ S.M, ∀ w : Annuli (b q) K,
        Sparse univ (w.record (occurrences S.M) f i) q (l q*levels S.n)) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece f i)) : Fits P := by
  obtain ⟨J,T,H,g⟩ := Budget.constants R3 pk.le
  obtain ⟨c,a,h,D,pc,pa,pd,t⟩ := next
  refine ⟨_,_,1+h,J+D,pb.add pc,(pl.add pa).add (Expo.const ((H+1)*T+3)),by omega,?_⟩
  intro q u pu S s
  obtain ⟨f,test,child⟩ := plan q S s
  obtain ⟨p,adapted,v⟩ := Budget.spatial g S.positive pu f S.size
  obtain ⟨r⟩ := spatial_program v pk adapted (fun _ => filter_subset _ _) test
  rw [← Nat.mul_assoc] at r
  exact step (Sample.continue_on adapted r (Budget.ordinary _ _ _)
    fun i hi => Solved.apply_rep (t q u pu) (child i hi))

theorem ordered (next : Fits Q) (pb : Poly b) (pl : Expo l)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → ℤ,
      (∀ w : Blocks ℤ (b q), Sparse univ (w.record (occurrences S.M) f) q (l q*levels S.n)) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece f i)) : Fits P := by
  obtain ⟨c,a,h,D,pc,pa,pd,t⟩ := next
  refine ⟨_,_,1+h,1+D,pb.add pc,(pl.add pa).add (Expo.const 2),by omega,?_⟩
  intro q u pu S s
  obtain ⟨f,test,child⟩ := plan q S s
  obtain ⟨p,adapted,v⟩ := Budget.ordered (by decide : 0 < 1) S.positive pu f S.size
  obtain ⟨r⟩ := ordered_program v adapted (fun _ => filter_subset _ _) test
  rw [← Nat.mul_assoc] at r
  exact step (Sample.continue_on adapted r (Nat.le_mul_of_pos_right 2 (levels_pos _))
    fun i hi => Solved.apply_rep (t q u pu) (child i hi))

theorem group (next : Fits Q)
    (plan : ∀ q S, P q S → ∃ (x : Finset S.label → R3) (a : Finset S.label → ℝ),
      (∀ i ∈ S.M, 0 < a i) ∧
      ∀ (c : Finset S.label → ℕ × ℕ) i, i ∈ S.M →
      ∀ g, Grouping.Class (S.piece c i).M x a g → Q q (S.piece c i)) : Fits P := by
  obtain ⟨D,pack⟩ := Spatial.packing R3 4000
  refine next.partition (Expo.const (D*2+1)) ?_
  intro q S s
  obtain ⟨x,a,pos,good⟩ := plan q S s
  obtain ⟨g,c,G,bound⟩ := Grouping.grouping S.M x pos pack
  refine ⟨ℕ × ℕ,c,?_,fun i hi => represents (good c i hi g (G.restrict i))⟩
  convert bound.trans (Budget.groups_cost S.size _) using 1
  congr 2
  exact Subsingleton.elim _ _

end Fits


end Voronoi.Rate
