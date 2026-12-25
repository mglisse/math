import Voronoi.AffineStars.Sweep

/-!
# Reading the same slices from right to left
-/

namespace Voronoi.AffineStars

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

def flip (Y : α × α → ι → Sketch α h) (z : α × α) (i : ι) := (Y z i).rev

theorem minus (q : Form) (z : ℝ) : value (-q) z = -value q z := by
  simp only [value,Prod.fst_neg,Prod.snd_neg]
  ring

variable [Fintype ι] [LinearOrder ι]

def Back (E : Finset (α × α)) (Y : α × α → ι → Sketch α h) (k l : ℕ) :=
  ∀ z ∈ E, ∀ e ∈ near E z (zone k), ∀ f ∈ near E z (zone k),
    Usually l (fun i => (Y z i).check e.2 e.1 f.2 f.1)

theorem Sweep.reverse (s : Sweep E Y p t k l) (d : Back E Y k l) :
    Sweep E (flip Y) (-p) t k (l+l) := by
  refine ⟨s.times,?_,?_,?_,fun z m i a x j y n b e =>
    (Y z i).rev_ne (s.diff z m i a x j y n b e)⟩
  · intro z m i c d
    rw [flip,Sketch.rev_lt,s.rank z m,Pi.neg_apply,Pi.neg_apply,minus,minus,neg_lt_neg_iff]
  · intro z m x n i
    funext a b c
    exact congrFun (congrFun (congrFun (s.signs z m x n i) b) a) c
  intro z m e j f o
  exact ((d z m e j f o).and (d z m f o e j)).imp
    fun _ u => Sketch.rev_check _ _ _ _ _ u.1 u.2

theorem Sweep.twice (s : Sweep E Y p t k l) : Sweep E Y p t k (l+l) :=
  ⟨s.times,s.rank,s.signs,(fun z m e j f n => (s.valid z m e j f n).trans (Nat.le_add_right ..)),s.diff⟩

end
end Voronoi.AffineStars
