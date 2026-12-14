import Voronoi.Short.Slow
import Voronoi.Exponent.GeometricTests

/-!
# Boundedly many ordered partitions of a colored family
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {P Q W : ℕ → Sample R3 χ → Prop} {u v : ℕ}

/-- Only the width classes incur a whole power of the logarithm.
The function f bounds the losses charged within a single class. -/
def Feasible (a : ℕ) (P : ℕ → Sample R3 χ → Prop) : Prop :=
  ∃ (B : ℕ) (f : ℕ → ℕ), Slow f ∧ (∀ h, 1 ≤ f h) ∧
    ∀ q S, q = levels S.n → P q S → Divided S.M (B*q^a) (f q)

namespace Feasible

theorem at_rep (h : ∀ T, q = levels T.n → P q T → Divided T.M u v)
    (l : q = levels S.n) (r : Represents (P q) S) :
    Divided S.M u v := by
  obtain ⟨L,sk,s,p⟩ := r
  exact h { S with L := L, sites := sk, s := s } l p

theorem normalize (h : Feasible a Q) (sub : ∀ q S, P q S → Represents (Q q) S) :
    Feasible a P := by
  obtain ⟨B,f,x,y,z⟩ := h
  exact ⟨B,f,x,y,fun q S l t => at_rep (z q) l (sub q S t)⟩

theorem mono (h : Feasible a Q) (sub : ∀ q S, P q S → Q q S) :
    Feasible a P := h.normalize fun q S p => represents (sub q S p)

theorem grow (h : Feasible a P) (l : a ≤ b) : Feasible b P := by
  obtain ⟨B,f,x,y,z⟩ := h
  refine ⟨B,f,x,y,fun q S e t => (z q S e t).grow ?_ le_rfl⟩
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (levels_pos _) l)

theorem either (h : Feasible a P) (d : Feasible a Q) :
    Feasible a (fun q S => P q S ∨ Q q S) := by
  obtain ⟨B,f,x,y,z⟩ := h
  obtain ⟨C,g,p,_,r⟩ := d
  refine ⟨B+C,_,x.add p,fun h => (y h).trans (Nat.le_add_right _ _),?_⟩
  rintro q S e (w|w)
  · exact (z q S e w).grow (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · exact (r q S e w).grow (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (Nat.le_add_left _ _)

theorem single (small : ∀ q S, P q S → ∀ i ∈ S.M, ∀ j ∈ S.M, j = i) : Feasible 0 P := by
  refine ⟨1,_,Slow.const 1,fun _ => le_rfl,?_⟩
  intro q S _ p
  rw [pow_zero,mul_one]
  exact (few (card_le_one.mpr (fun _ x _ y => small _ _ p _ y _ x))).one

theorem one_center (small : ∀ q S, P q S → ∀ i ∈ S.M, ∀ j ∈ S.M, S.X j = S.X i) :
    Feasible 0 P := by
  refine ⟨1,_,Slow.const 1,fun _ => le_rfl,?_⟩
  intro q S _ p
  rw [pow_zero,mul_one]
  refine (one_per_pair ?_).one
  intro e
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨m,a,b,lt⟩ := Sample.hit hi
  obtain ⟨u,v,w,_⟩ := Sample.hit hj
  have eq := small q S p _ u _ m
  cases χ with
  | none => exact S.center_inj m u eq
  | some d =>
    have t : Recorded d S.L S.M S.X S.color := S.s.checks
    exact t.once _ m _ u eq _ a _ b lt v w

theorem split (next : Feasible a Q) (b c : ℕ)
    (splitter : ∀ q S, P q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ c * levels S.n ^ b ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) :
    Feasible (a+b) P := by
  obtain ⟨B,f,x,y,t⟩ := next
  refine ⟨c*B,f,x,y,?_⟩
  intro q S e p
  obtain ⟨β,z,sm,child⟩ := splitter q S p
  rw [← e] at sm
  rw [show c*B*q^(a+b) = (c*q^b)*(B*q^a) by rw [pow_add]; ring]
  exact Divided.split sm fun i hi => at_rep (t q) (S:=S.piece z i) e (child i hi)

theorem fixed_partition (next : Feasible a Q) (c : ℕ)
    (splitter : ∀ q S, P q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ c ∧ ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) :
    Feasible a P := next.split 0 c (by simpa only [pow_zero,mul_one] using splitter)

theorem dichotomy (yes : Feasible a Q) (no : Feasible a W)
    (test : ∀ q S, P q S → ∃ z : Finset S.label → Bool,
      ∀ i ∈ S.M, Q q (S.piece z i) ∨ W q (S.piece z i)) : Feasible a P := by
  refine (yes.either no).fixed_partition 2 ?_
  intro q S h
  obtain ⟨z,t⟩ := test q S h
  exact ⟨Bool,z,(card_le_univ _).trans (by decide),fun i hi => represents (t i hi)⟩

end Feasible

end
end Voronoi.Short
