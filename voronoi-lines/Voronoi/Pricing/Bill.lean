import Voronoi.Pricing.Rank

/-!
# A bound for the cost of the rank partition
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l d₁ b₁ j₁ h₁ r₁ k₁ : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

theorem scale_poly (a : Poly B k₁) : Poly B (fun x => scale (k₁ x)) :=
  (((Poly.const 2).mul a).add (.const 10)).pow 2

theorem plus_one (a : h ≤ tower r) (k : ℕ) : h+1 ≤ scale k * tower r := by
  have b : 2 ≤ scale k := (by decide : 2 ≤ 10^2).trans (Nat.pow_le_pow_left (by omega) _)
  exact le_trans (by have := Towers.pos r; omega : h+1 ≤ 2*tower r)
    (Nat.mul_le_mul_right _ b)

theorem bill_cost (a : Poly B k₁) (b : Poly B r₁) (h : ∀ x, h₁ x ≤ tower (r₁ x)) :
    Charge B W (fun x => bill (k₁ x) (r₁ x) (h₁ x+1)) :=
  (((scale_poly a).charge.power a).add b.charge).mono fun x =>
    rank_bill (plus_one (h x) _)

theorem moment_cost (b : Poly B b₁) (r : Poly B (fun x => 2^(r₁ x))) :
    Poly B (fun x => moment (b₁ x) (r₁ x)) := by
  have m (i : ℕ) : Agreement.power i + 1 = 2*2^i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Agreement.power,pow_succ,←mul_assoc,←ih]
      omega
  exact (((Poly.const 2).mul r).mono
    (g:=fun x => Agreement.power (r₁ x)) fun x => (Nat.le_succ _).trans (m _).le).mul b

end
end Voronoi.Pricing
