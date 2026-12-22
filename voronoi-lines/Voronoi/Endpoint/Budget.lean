import Voronoi.Endpoint.Transitions

/-!
# A local price budget from a graph test on split levels
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

omit [LinearOrder ι] in
theorem Comparable.sub (c : Comparable p B K) (l : ∀ e, A e ⊆ B e) :
    Comparable p A K :=
  fun _ _ _ _ u v => c _ _ _ _ (u.imp (fun a => l _ a) (fun a => l _ a))
    (v.imp (fun a => l _ a) (fun a => l _ a))

namespace Grid

variable [Fintype α] [Fintype ι] [Nonempty ι]

theorem Test.sub (a : g.Test B L b C) (l : ∀ e, A e ⊆ B e) :
    g.Test A L b C := by
  rintro H m ⟨x,h,q⟩
  apply a H m
  refine ⟨x,?_,q⟩
  intro i e
  obtain ⟨p,j,w,k,y,z⟩ := h i e
  exact ⟨p,j,l _ w,k,l _ y,z⟩

def factor (D b C h : ℕ) := 1 + Fork.expense D b C h * (D*2)^2

theorem charges (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p B K)
    (p : 2 ≤ b) (test : g.Test B (D*2) b C) (size : g.levels.card ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (B e).Nonempty → e ∈ U) :
    LocalBudget g.time B (factor D b C h*U.card) (factor D b C h) := by
  intro A P l a
  obtain ⟨Q,q,e⟩ := g.credit a
  have t : ∀ x, (A x).Nonempty → x ∈ U := fun x w => sub x (w.mono (l x))
  have v := Fork.split_count k pack (cmp.sub l) q p (test.sub l) size card t
  rw [e] at v
  apply (Fork.leaves g k pack t).trans
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ v) _).trans ?_
  rw [← mul_add,factor,add_mul,one_mul,mul_right_comm (Fork.expense D b C h) ((D*2)^2)]
  exact Nat.add_le_add_right (Nat.le_add_right ..) _

end Grid

end
end Voronoi.Endpoint
