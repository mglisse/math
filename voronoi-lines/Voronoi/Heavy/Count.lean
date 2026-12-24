import Voronoi.Heavy.Tickets
import Voronoi.Repetition.Growth

/-!
# A double logarithmic bound for repetitions in an arbitrary forest
-/

namespace Voronoi.Heavy

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E G : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ}

def cost (b h : ℕ) :=
  Short.price b h * (bits h + 1)^b + Short.price b h + bits h ^ b

theorem slow (b : ℕ) : Short.Slow (cost b) := by
  have t : Short.Slow bits := Short.Slow.log.add (.const 1)
  have f := Short.slow b
  exact ((f.mul ((t.add (.const 1)).pow b)).add f).add (t.pow b)

theorem power (b : ℕ) : ∃ k : ℕ, ∀ h, cost b h ≤ (Nat.log 2 h + 2)^k :=
  (Small.costs (slow b)).bound

theorem Forest.sum_paths (τ : Forest γ) (f : γ → ℕ) :
    ∑ s, ∑ v ∈ τ.path s, f v = ∑ v, f v :=
  sum_fiberwise _ _ _

theorem rest_bound (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (k : Test E b D) (p₀ : Ends E V) (c : Cover E U p L) :
    ∑ v, (rest E b v).card ≤
    Short.price b h * ((bits h + 1)^b * U.card) + Short.price b h * D * ∑ v, (V v).card := by
  have sub : ∀ v, rest E b v ⊆ E v := fun _ => filter_subset _ _
  have g := sum_le_sum (s:=univ) (fun s _ =>
    τ.path_bound s size (k.sub sub) (p₀.sub sub))
  rw [τ.sum_paths,sum_add_distrib,← mul_sum,← mul_sum,τ.sum_paths] at g
  exact g.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (c.visits τ size b)) _)

/-- Count each edge once per node. A ticket pays for one chain.
All remaining terms only use endpoints present at the node itself. -/
theorem count (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (k : Test E b D) (p₀ : Ends E V) (c : Cover E U p L) :
    ∑ v, (E v).card ≤ cost b h * (U.card + D * ∑ v, (V v).card) := by
  have g := sum_le_sum (s:=univ) (fun v _ => τ.at_node k p₀ size v)
  rw [sum_add_distrib,← mul_sum] at g
  refine g.trans ((Nat.add_le_add_right (rest_bound τ size k p₀ c) _).trans ?_)
  unfold cost
  ring_nf
  omega

end
end Voronoi.Heavy
