import Voronoi.Orders.Basic
import Voronoi.Exponent.Sparse

/-!
# From the geometric graph tests to a weighted density bound
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

open Voronoi.Exponent

variable {q L : ℕ} {G : α → α → Prop}

theorem orientation (s : Sparse univ G q L) (size : (univ : Finset α).card ≤ 2^q) :
    ∃ out : α → Finset α, (∀ x, (out x).card ≤ L * (4*(8*2)^3)) ∧
      ∀ x y, G x y → y ∈ out x ∨ x ∈ out y := by
  obtain ⟨A,b,t⟩ := s
  let F (_ : Unit) (T : α → α → Prop) (x y : α) :=
    T x y ∧ T ∈ A x ∧ T ∈ A y ∧ Layers.Simple T ∧ ¬ Layers.Model T univ q
  have g : Classes univ F (fun _ => A) q L := by
    refine ⟨?_,?_,fun _ => b,fun _ _ _ _ a => a.2.1⟩
    · exact fun _ T => ⟨fun _ _ ⟨r,x,y,a,e⟩ => ⟨a.1 r,y,x,a,e⟩,fun x h => h.2.2.2.1.2 x h.1⟩
    · intro _ _ a
      obtain ⟨x,y,h⟩ := a.edge
      exact h.2.2.2.2 (a.weaken fun _ _ f => f.1)
  obtain ⟨o,bd,d⟩ := g.orient (by decide : 1 ≤ 2) size
  refine ⟨o (),bd (),fun x y h => ?_⟩
  obtain ⟨T,a,z,p,r,m⟩ := t x y h
  exact d () T x (mem_univ _) y (mem_univ _) ⟨m,a,z,p,r⟩

omit [LinearOrder α] in
theorem oriented (out : α → Finset α) (size : ∀ x, (out x).card ≤ D)
    (s : ∀ e ∈ E, e.2 ∈ out e.1 ∨ e.1 ∈ out e.2) : Cheap E (2*D) := by
  intro p
  let w := fun x y => if y ∈ out x then p x else 0
  have b : ∑ x, ∑ y, w x y ≤ D * ∑ x, p x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold w
    rw [← sum_filter]
    simpa using Nat.mul_le_mul_right (p x) (size x)
  calc
    _ ≤ ∑ e ∈ E, (w e.1 e.2 + w e.2 e.1) := by
      refine sum_le_sum fun e he => ?_
      unfold w
      rcases s _ he with a|a
      · rw [if_pos a]
        exact (min_le_left _ _).trans (Nat.le_add_right _ _)
      · rw [if_pos a]
        exact (min_le_right _ _).trans (Nat.le_add_left _ _)
    _ ≤ ∑ e : α × α, (w e.1 e.2 + w e.2 e.1) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := by
      rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,
        sum_comm (f:=fun x y => w y x),mul_assoc,two_mul]
      exact Nat.add_le_add b b

def density (L : ℕ) := 2 * (L * (4*(8*2)^3))

theorem cheap (s : Sparse univ G q L) (size : (univ : Finset α).card ≤ 2^q)
    (sub : ∀ e ∈ E, G e.1 e.2) : Cheap E (density L) := by
  obtain ⟨o,b,c⟩ := orientation s size
  exact oriented o b fun e m => c _ _ (sub e m)

end
end Voronoi.Orders
