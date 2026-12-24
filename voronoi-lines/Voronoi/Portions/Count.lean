import Voronoi.Portions.Records

/-!
# A counting rule for triples with two local pairs and one repeated pair
-/

namespace Voronoi.Portions

open Finset Heavy
open scoped Classical
noncomputable section

variable {α γ κ ι β : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {A : Finset ι} {U : Finset κ} {s l r : ι → κ} {p : κ → α × α}
variable {x y z : ι → α} {v w : γ} {f : ι → γ} {g : ι → β}
variable {b h D K L M : ℕ}

/-- The bound needed inside one portion. -/
def Local (A : Finset ι) (f : ι → γ) (x y z : ι → α) (K : ℕ) :=
  ∀ v, (part A f v).card ≤ K * ((read A f (edge x y) v).card + load A f x y z v)

def toll (b h K D M : ℕ) := K * (cost b h * (1 + D*(2*M)) + 2*M)

/-- The three pairs can use unrelated records. A short pair's record
follows one chain in the forest. Each other record pays at M nodes. -/
theorem count (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (a : Records A U p x y s) (c : Chain A f s)
    (l₀ : Records A U p x z l) (r₀ : Records A U p y z r)
    (lc : Few A f l M) (rc : Few A f r M)
    (k : Test (read A f (edge x y)) b D) (local₀ : Local A f x y z K) :
    A.card ≤ U.card * toll b h K D M := by
  have v := long l₀ r₀ lc rc
  have w := (edges τ size a c k z).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ v) _))
  have g := sum_le_sum (s:=univ) (fun v _ => local₀ v)
  rw [← mul_sum,sum_add_distrib] at g
  have eq : A.card = ∑ v, (part A f v).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  exact (eq.le.trans g).trans ((Nat.mul_le_mul_left _ (Nat.add_le_add w v)).trans_eq (by
    unfold toll; ring))

theorem small (b M : ℕ) {u v : ℕ → ℕ} (a : Repetition.Small u) (c : Repetition.Small v) :
    Repetition.Small (fun h => toll b h (u h) (v h) M) :=
  a.mul (((Repetition.Small.costs (slow b)).mul
    ((Repetition.Small.const 1).add (c.mul (Repetition.Small.const (2*M))))).add
      (Repetition.Small.const (2*M)))

end
end Voronoi.Portions
