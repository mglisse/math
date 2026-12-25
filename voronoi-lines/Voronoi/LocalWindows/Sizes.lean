import Voronoi.LocalWindows.Names

/-!
# Counting with a separate order at every copy
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}
variable {U : α → Finset (Word k)} {Z : Type} [Fintype Z]
variable {e : Z → γ} {X : Fin b → Z → ι} {V : Bool → Z → β}

omit [LinearOrder ι] in
theorem mass (E : Finset γ) (A : γ → Finset ι) (d : 0 < L) :
    ∑ e ∈ E, (A e).card ≤ L*(E.card + Fintype.card (Groups E A L)) := by
  calc
    _ ≤ ∑ e ∈ E, L*((A e).card / L+1) := sum_le_sum fun _ _ => (Nat.lt_mul_div_succ _ d).le
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,cardinal,sum_const,smul_eq_mul,mul_one,add_comm E.card]

variable [Fintype α]

theorem count (d : 0 < k) (p : Rule k L C M) (l : 1 < L)
    (size : ∀ a, width (P a) ≤ M) (c : Paid f A P E) (test : Test f A E (k+1) D) :
    ∑ e ∈ E, (A e).card ≤ L*(E.card + D*(8*C*weight P)) := by
  have b := groups (e:=fun z : Groups E A L => z.1.val) d p l size c test
    (fun z => z.1.property) appearance rise (fun _ _ => orderEmbOfFin_mem ..) nonoverlap
  exact (mass E A (by omega : 0 < L)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left b _))

def multiplier (k r : ℕ) := amount k r * (1+8*price k r)

theorem estimate (d : 0 < k) (size : ∀ a, (P a).card ≤ N)
    (c : Paid f A P E) (test : Test f A E (k+1) D) :
    ∑ e ∈ E, (A e).card ≤ multiplier k (Towers.logStar (4*N)) * (E.card + D*weight P) := by
  let r := Towers.logStar (4*N)
  have l : 1 < amount k r := Nat.one_lt_pow (by omega) (distinct d)
  have bound a := (width_size (P a)).trans (Nat.mul_le_mul_left 4 (size a))
  have u := count d (simultaneous d (4*N)) l bound c test
  refine u.trans ?_
  change amount k r * (E.card + D*(8*price k r*weight P)) ≤ amount k r * (1+8*price k r) * _
  rw [mul_assoc (amount k r)]
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul]
  have e : D*(8*price k r*weight P) = 8*price k r * (D*weight P) := by ring
  rw [e,mul_add (8*price k r)]
  omega

end
end Voronoi.LocalWindows
