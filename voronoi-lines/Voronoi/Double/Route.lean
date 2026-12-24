import Voronoi.Double.After

/-!
# A single estimate from the initial tests and the geometric comparisons
-/

namespace Voronoi.Double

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
variable [PartialOrder γ] [LinearOrder τ]
variable {C : ι → ι → Prop} {A : Bool → ι → γ} {z : ι → γ}

/-- The spatial and angular hypotheses for a class of marks. Here
C runs from a covered mark to a larger covering mark. -/
structure Route (I : Finset ι) (a : Trio ι α) (p q d r z : ι → γ)
    (w w' : γ → τ) (C : ι → ι → Prop) (f : ι → β) (h F N : ℕ) : Prop where
  valid : a.Valid I
  single : a.Local I f N
  initial : Launch I a p q d r z w w' h F N
  strict : ∃ y : ι → ℝ, ∀ i ∈ I, ∀ j ∈ I, C i j → y i < y j
  cover : Larger I a C p r f N
  next : ∀ J ⊆ I, Depot.Free J C →
    ∃ (t : ι → γ) (G : ι → Prop), After J a t p q d r w w' G f h F N

def rate (h N : ℕ) := setup N + N*extra N (late h N)

theorem rate_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => rate h (u h)) :=
  (setup_small a).add (a.mul (extra_small a (late_small a)))

variable [Nonempty γ] [Fintype γ]

theorem Route.count (u : Route I a p q d r z w w' C f h F N)
    (tree : Tree γ F) (ord : Walks w w') : I.card ≤ a.width I * rate h N := by
  obtain ⟨J,j,b,A,v,g⟩ := u.initial.obtain tree ord u.valid
  obtain ⟨y,c⟩ := u.strict
  have large : Larger J a C p r f N := by
    refine ⟨fun _ m _ n => u.cover.1 _ (j m) _ (j n),?_⟩
    intro L l q law
    obtain ⟨t,H,d,e,f,z⟩ := u.cover.2 _ (l.trans j) q
      fun _ m => ⟨j (law _ m).1,(law _ m).2⟩
    exact ⟨t,H,fun _ m => d _ (j m),e,f,z⟩
  have unpaid (L) (l : L ⊆ J) (free : Depot.Free L C) :
      L.card ≤ a.width I*N*late h N := by
    have d := l.trans j
    have a₀ := u.initial.sub d
    obtain ⟨t,G,z⟩ := u.next _ d free
    obtain ⟨s⟩ := a₀.fine.get tree ord a₀.size a₀.low
      ((card_le_card (image_mono _ d)).trans (width I a none))
    exact z.count tree ord (u.valid.sub d) (v.sub l) s a₀.low
      (fun c _ m => g c _ (l m)) a₀.leaf (u.single.sub d)
  have size := Depot.remove tree ord.left (u.valid.sub j) v y
    (fun _ m _ n => c _ (j m) _ (j n)) large (u.single.sub j) unpaid
  exact (b.trans (Nat.add_le_add_left size _)).trans_eq (by unfold rate; ring)

end
end Voronoi.Double
