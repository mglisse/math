import Voronoi.StarChecks.Crossing

/-!
# All comparisons on a small set of edges
-/

namespace Voronoi.StarChecks

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {N : Finset (α × α)}

def allowance (l n : ℕ) := n*(n*(4+l))

variable [Fintype ι] [LinearOrder ι]

theorem good (s : Sweep E Y p t k l) (m : z ∈ E)
    (u : T ⊆ near E z (zone k)) (v : T.card ≤ n) :
    Usually (allowance l n) (Good Y z (near E z (zone k)) T) := by
  let Q e f i := (∀ a b, Agree Y z (near E z (zone k)) i (ends a e) (ends b f)) ∧
    (Y z i).check e.1 e.2 f.1 f.2
  have h (e) (j : e ∈ T) (f) (o : f ∈ T) : Usually (4+l) (Q e f) :=
    (agree s m e f).and (s.valid z m e (u j) f (u o))
  have a (e) (j : e ∈ T) : Usually (n*(4+l)) (fun i => ∀ f ∈ T, Q e f i) :=
    Usually.all v (h e j)
  refine (Usually.all v a).imp ?_
  exact fun _ d => ⟨fun _ _ x y => (d _ x _ y).1,fun _ _ x y => (d _ x _ y).2,
    fun _ c _ _ x y a => s.diff _ (mem_near.mp c).last _ a _
      (mem_near.mp (u x)).last _ (mem_near.mp (u y)).last⟩

end
end Voronoi.StarChecks
