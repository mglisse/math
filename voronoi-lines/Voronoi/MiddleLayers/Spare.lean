import Voronoi.AffineWalks.Statement

/-!
# Keeping enough spare layers on both sides
-/

namespace Voronoi.MiddleLayers

open Finset Log Compression Fast Chase OffsetWalks WalkCharts Slopes StablePaint AffinePieces AffineWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {t z₀ : ι → α × α → ℝ}
variable {p L : α × α → Form} {D : ι → α × α → α × α → ℕ}
variable {I J B : Finset ι} {b : ℕ} {i j l : ι}

def length (b : ℕ) := (b+1)+StablePaint.layers+(b+1)

def Hits (I : Finset ι) (b : ℕ) (Q : ι → Prop) :=
  ∀ J ⊆ I, b < J.card → ∃ j ∈ J, Q j

theorem hits {Q : ι → Prop} (d : Hits I b Q) (r : Fin (b+1) → ι)
    (s : StrictMono r) (u : ∀ i, r i ∈ I) : ∃ i, Q (r i) := by
  have v : univ.image r ⊆ I := image_subset_iff.mpr fun i _ => u i
  have z : b < (univ.image r).card := by
    rw [card_image_of_injective _ s.injective,card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,l,w⟩ := d _ v z
  obtain ⟨i,_,rfl⟩ := mem_image.mp l
  exact ⟨i,w⟩

def mid (b : ℕ) (i : Fin StablePaint.layers) : Fin (length b) :=
  ⟨b+1+i,by unfold length; omega⟩

theorem strict (b : ℕ) : StrictMono (mid b) := by
  intro i j h
  simp [mid,h]

end
end Voronoi.MiddleLayers
