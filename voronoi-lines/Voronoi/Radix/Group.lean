import Voronoi.Radix.Charge

/-!
# Applying the grouped estimate to the list of triples
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}
open Revisits Fine Depot Timeline Tickets Branches Lanes Heavy Origins
variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι}
variable {p r s t : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {g : ι → ν} {a : Trio ι α}
variable [PartialOrder γ]

/-- The extra charge for grouping is small as a function of h. -/
def factor (h m : ℕ) := 3*(fee h*m)

theorem factor_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => factor h (u h)) :=
  (Small.const 3).mul ((((Small.log.add (.const 1)).mul (.const 32)).mono fee_le).mul a)

theorem finish (tree : Forest γ) (sz : I.card ≤ 2^h)
    (last : ∀ J ⊆ I, ∀ r s : ι → γ, (∀ i ∈ J, t i ≤ r i ∧ r i ≤ p i ∧ p i ≤ s i) →
      ∀ U ⊆ J, ∀ o, Region J U p r o → U.card ≤ price U a (fun i => (r i,s i,k i)) p * m) :
    Finish I a p t k (factor h m) := by
  intro J j L v
  obtain ⟨long,r,s,pos,short⟩ := v
  have z := count (a:=a) (k:=k) tree ((card_le_card j).trans sz)
    (fun _ l => (pos _ l).2.1) (fun _ l => (pos _ l).2.2)
    (fun U u => last _ j r s pos _ u)
  have b := Nat.add_le_add (Nat.add_le_add short (long false)) (long true)
  exact z.trans ((Nat.mul_le_mul_right _ b).trans_eq (by unfold factor; ring))

end
end Voronoi.Radix
