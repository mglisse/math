import Voronoi.FineLists.Acquire
import Voronoi.Revisits.Finish

/-!
# The repeated visits before a return
-/

namespace Voronoi.ReturnLists

open Finset Fine Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable [PartialOrder γ] [LinearOrder τ]
variable [LinearOrder δ] {y : ι → τ} {H W : ι → δ}
variable [Fintype α] {v₀ : ι → γ}
open Revisits (Comes returning Given charge closeCount narrow smaller larger Finish Localized Free Times both)

/-- The extra group count is bounded from the original fine list.
In particular its price need not be paid again on taking a subset.
Here y is the larger time and W is its scale. -/
structure Close (I : Finset ι) (a : Trio ι α) (p t r v₀ : ι → γ)
    (G : ι → Prop) (f : ι → β) (R : ι → ι → Prop) (k : ι → κ) (y : ι → τ)
    (H W : ι → δ) (h K N : ℕ) : Prop where
  here : Localized I a.short f R
  time : Times I a.short k y H W R
  groups : units I a.short k ≤ K*N
  known : Knows I p y
  travel : a.Local I y N
  graph : ∀ J ⊆ I, Free J R →
    ∃ b D, 3 ≤ b ∧ RunLists.Cost 0 h b D N ∧
      RunLists.Test J y a.short (fun i j => k i = k j) h b D
  pair : Knows I (fun i => (a.short i,f i)) (fun i => (r i,v₀ i))
  rest : ∀ j ∈ I, Comes I R j → ¬ G j → t j ≤ r j ∧ r j ≤ p j ∧ p j ≤ v₀ j

omit [Fintype α] in
theorem Close.sub (u : Close I a p t r v₀ G f R k y H W h K N) (s : J ⊆ I) :
    Close J a p t r v₀ G f R k y H W h K N :=
  ⟨fun _ m _ n => u.here (s m) (s n),u.time.sub s,(units_sub s _ _).trans u.groups,
    u.known.sub s,u.travel.sub s,fun _ l => u.graph _ (l.trans s),u.pair.sub s,
    fun _ m ⟨i,n,g⟩ => u.rest _ (s m) ⟨i,s n,g⟩⟩

/-- The time of a mark on a long pair comes free with the coarse
record. Only the short pair needs a new repeated-edge test. -/
theorem Close.free (u : Close I a p t r v₀ G f R k y H W h K N)
    (z : Ready I a p q d s G f h K N) (x : Free I R) :
    I.card ≤ K*closeCount N := by
  obtain ⟨b,D,big,c,g⟩ := u.graph I Subset.rfl x
  have b₀ : K*N ≤ K*(N+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have prices (c) : units I (a.long c) y ≤ K*(N+1) := by
    refine (reduce ?_).trans ((z.long c).trans (by rw [mul_add,mul_one]; omega))
    exact fun _ m _ n _ => u.known m n
  exact (FineLists.short z.ok z.size c (u.groups.trans b₀) prices
    (u.time.unique x big) g (fun _ _ _ _ _ eq => eq) u.travel).trans_eq (by rw [closeCount,mul_assoc])

end
end Voronoi.ReturnLists
