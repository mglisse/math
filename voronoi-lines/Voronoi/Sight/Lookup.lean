import Voronoi.Sight.Stage

/-!
# Reading a directed edge at the leaf of the approximate normal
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

/-- The order on the angular tree. The cell of a mark is allowed
to depend on the accuracy. Only its descendant needs to be known
from the chosen direction. -/
def Lookup (a : Trio ι α) (f : ι → β) (V : ι → X) (h N : ℕ) (I : Finset ι) :=
  ∃ (γ τ : Type) (_nodes : PartialOrder γ) (_order : LinearOrder τ)
    (w : γ → τ) (q r : ι → γ), Traversal w ∧
    Cells I a q w (fun _ => ()) f h N ∧ (∀ i ∈ I, q i ≤ r i) ∧ Knows I V r

theorem Lookup.count (z : Lookup a f V h N I) (ok : a.Valid I) (sz : I.card ≤ 2^h)
    (short : units I a.short V ≤ K) (bands : units I a.short f ≤ K)
    (long : a.width I ≤ K) (single : a.Local I f N) : I.card ≤ K*fee N := by
  obtain ⟨γ,τ,nodes,order,w,q,r,ord,cells,b,k⟩ := z
  apply directions cells ok ord sz b ((reduce (fun _ m _ n _ => k m n)).trans short) bands _
    single
  intro c
  unfold Trio.width at long
  cases c <;> omega

theorem lookup (z : Select I N (Lookup a f V h N)) (ok : a.Valid I) (sz : I.card ≤ 2^h)
    (short : units I a.short V ≤ K) (bands : units I a.short f ≤ K)
    (long : a.width I ≤ K) (single : a.Local I f N) : I.card ≤ K*(fee N*N) := by
  rw [← mul_assoc]
  exact z.pay fun _ j _ v => v.count (ok.sub j) ((card_le_card j).trans sz)
    ((units_sub j _ _).trans short) ((units_sub j _ _).trans bands)
    ((Trio.width_sub j _).trans long) (single.sub j)

end
end Voronoi.Sight
