import Voronoi.StarChecks.Longer

/-!
# A reference extending each edge at either end
-/

namespace Voronoi.LocalArms

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars StarChecks Compression Chase
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α}

abbrev Refs (V : Bool → α × α → β) (F S : Finset (α × α))
    (P : α × α → α × α → Prop) (R : Bool → α × α → α × α) :=
  Later V F S univ (fun _ : Unit => P) R

def tag (Y : α × α → ι → Sketch α h) (R : Bool → α × α → α × α) (e : α × α) (i : ι) :=
  (Y e i).side (R true e).1 (R true e).2 e.1

theorem step (u : Retains V) (b : Refs V F S P R) (d : F ⊆ E) (x : e ∈ S) (a : Bool) :
    Steps E e 1 (R a e) :=
  (Steps.start (d (b.sub x))).next (u.refines (b.atEnd x a).2.symm) (d (b.atEnd x a).1)

theorem expand_subset {δ : Type} {W T : Finset δ} {R : Bool → δ → δ}
    (a : W ⊆ T) (s : ∀ i e, e ∈ W → R i e ∈ T) : expandSet R W ⊆ T :=
  union_subset (union_subset a (image_subset_iff.mpr (s false))) (image_subset_iff.mpr (s true))

theorem around (u : Retains V) (b : Refs V F S P R) (d : F ⊆ E)
    (w : W ⊆ S) (s : W ⊆ near E z n) :
    expandSet R W ⊆ near E z (n+1) := by
  refine expand_subset (fun _ m => mem_near.mpr ((mem_near.mp (s m)).long (by omega))) ?_
  intro a e m
  exact mem_near.mpr ((mem_near.mp (s m)).join (step u b d (w m) a))

end
end Voronoi.LocalArms
