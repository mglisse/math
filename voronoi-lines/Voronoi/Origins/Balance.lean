import Voronoi.Radix.Fees

/-!
# Grouping before using the angular count
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]
open Exponent.Nearest
variable {X : Type} [PseudoMetricSpace X]
variable {x : ι → X} {o : X} {S : ℝ} {Y W A B T : ι → ℝ}
variable {c : γ → X} {len : γ → ℝ}
variable {o₀ : γ}

variable (l : Layout I p t len c x Y A B)
include l

theorem zone_count (w : Travel I a Y T N)
    (u : Angular I a (fun i => (r i,s i,k i)) p x A B T m)
    (v : ∀ i ∈ I, t i ≤ r i ∧ r i ≤ p i ∧ p i ≤ s i)
    (z : Zone I p r o₀) :
    I.card ≤ price I a (fun i => (r i,s i,k i)) p * (m + 2*(N+m)) := by
  exact Radix.region_count l (Subset.refl _) w u v z

def due (h N m : ℕ) := Radix.factor h (m + 2*(N+m))

omit l in
theorem due_small {u v : ℕ → ℕ} (a : Small u) (b : Small v) :
    Small (fun h => due h (u h) (v h)) :=
  Radix.factor_small (b.add ((Small.const 2).mul (a.add b)))

/-- The angular estimate can forget all the records except k.
No origin or distance scale has to be fixed in advance. -/
theorem balance (tree : Forest γ) (sz : I.card ≤ 2^h) (w : Travel I a Y T N)
    (u : Angular I a k p x A B T m) : Finish I a p t k (due h N m) := by
  apply Radix.finish tree sz
  intro J j r s pos V d o g
  apply Radix.region_count (l.sub j) d (fun _ y => w _ (y.trans (d.trans j))) _ pos g
  intro U y room
  refine (u _ (y.trans (d.trans j)) room).trans (Nat.mul_le_mul_right _ ?_)
  exact change _ (fun _ _ _ _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2) _

end
end Voronoi.Origins
