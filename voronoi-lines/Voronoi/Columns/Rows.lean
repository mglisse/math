import Voronoi.Columns.Blocks

/-!
# A bound linear in the alphabet up to any fixed iterated logarithm
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

open Agreement
variable {f g : ℕ → α}

theorem Few.rows (l : Few n B f g) (u : Word s n S f) (v : Word s n S g)
    (w : ∀ b ≤ n, Budget s b A p) :
    n ≤ S.card*((2*A+1)*(B*(2*p)^2+1)) := by
  by_cases z : n = 0
  · exact z.le.trans (Nat.zero_le _)
  have size := card_pos.mpr (show S.Nonempty from ⟨_,u.mem 0 (Nat.pos_of_ne_zero z)⟩)
  let t := B*(2*p)^2+1
  let b := n/t
  have e : b*t ≤ n := Nat.div_mul_le_self ..
  have r := w b (Nat.div_le_self ..)
  have a := (l.many e (by unfold t; omega : B*(2*p)^2 < t)).trans
    (Nat.add_le_add (u.charge e r) (v.charge e r))
  have bnd : b+1 ≤ S.card*(2*A+1) := by
    rw [mul_add,mul_one] at a
    rw [mul_left_comm b] at a
    rw [mul_add,mul_one,mul_left_comm _ 2,mul_comm S.card A]
    omega
  exact (Nat.lt_div_mul_add (a:=n) (show 0 < t from Nat.succ_pos _)).le.trans
    ((Nat.succ_mul b t).symm.le.trans (Nat.mul_le_mul_right _ bnd |>.trans_eq (mul_assoc ..)))

def Allowance (s B : ℕ) (f : ℕ → ℕ) :=
  ∀ m : ℕ, ∀ ⦃α : Type⦄ (S : Finset α), S.card ≤ m →
    ∀ n : ℕ, ∀ u v : ℕ → α, Word s n S u → Word s n S v → Few n B u v →
      n ≤ S.card * f m

theorem table (s B r : ℕ) :
    ∃ f, Bound r f ∧ Allowance s B f := by
  obtain ⟨A,p,g,w⟩ := uniform s r
  have v := g.input ((Bound.const B).mul (Bound.var.pow 2))
  refine ⟨_,(Bound.const (2*A+1)).mul
    (((Bound.const B).mul (((Bound.const 2).mul v).pow 2)).add (.const 1)),?_⟩
  intro m α S e n u v a c l
  have t := (l.total a c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _))
  exact l.rows a c fun _ h => w _ _ (h.trans t)

end
end Voronoi.Columns
