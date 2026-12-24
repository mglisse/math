import Voronoi.Sight.Angular

/-!
# The conditional estimate from given nodes to all marks
-/

namespace Voronoi.Sight

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]
variable {X : Type} {V : ι → X}
variable [PseudoMetricSpace X] {y : ι → X} {ρ : ι → ℝ}
variable {x : ι → X} {A B T Y : ι → ℝ}
variable [PartialOrder γ] {len : γ → ℝ} {center : γ → X}

/-- The remaining geometric conditions after short and long lists
have been obtained. They depend on the input family, without any
preassigned grouping. -/
def Final (I : Finset ι) (a : Trio ι α) (p t : ι → γ) (k : ι → κ) (f : ι → β)
    (h N : ℕ) :=
  ∃ (X : Type) (_d : PseudoMetricSpace X) (len : γ → ℝ) (c : γ → X)
    (x : ι → X) (Y A B T : ι → ℝ),
    Layout I p t len c x Y A B ∧ Travel I a Y T N ∧ Groups I a k f x A B T h N

theorem Final.sub (v : Final I a p t k f h N) (s : J ⊆ I) :
    Final J a p t k f h N := by
  obtain ⟨E,z,l,c,x,Y,A,B,T,b,w,u⟩ := v
  exact ⟨E,z,l,c,x,Y,A,B,T,b.sub s,fun _ j => w _ (j.trans s),u.sub s⟩

def cost (h N : ℕ) := due h N (expense N*N)

theorem cost_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => cost h (u h)) :=
  due_small a ((expense_small a).mul a)

theorem Final.count (v : Final I a p t k f h N) (tree : Heavy.Forest γ) (ok : a.Valid I)
    (sz : I.card ≤ 2^h) (single : a.Local I f N) :
    Finish I a p t k (cost h N) := by
  obtain ⟨E,z,l,c,x,Y,A,B,T,b,w,u⟩ := v
  exact balance b tree sz w (angular p u ok sz single)

end
end Voronoi.Sight
