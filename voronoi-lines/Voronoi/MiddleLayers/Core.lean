import Voronoi.MiddleLayers.Spare

/-!
# The same middle indices work for every comparison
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

theorem surround (u : length b ≤ I.card) :
    ∃ r : Fin StablePaint.layers → ι, StrictMono r ∧ (∀ i, r i ∈ I) ∧
      ∀ Q, Hits I b Q → ∀ i, ∃ l ∈ I, ∃ j ∈ I, l < r i ∧ r i < j ∧ Q l ∧ Q j := by
  obtain ⟨J,m,a⟩ := exists_subset_card_eq u
  let f := J.orderEmbOfFin a
  have t : ∀ j, f j ∈ I := fun j => m (J.orderEmbOfFin_mem a j)
  refine ⟨f ∘ mid b,f.strictMono.comp (strict b),fun _ => t _,?_⟩
  let x (i : Fin (b+1)) : Fin (length b) := ⟨i,by unfold length; omega⟩
  let y (i : Fin (b+1)) : Fin (length b) :=
    ⟨b+1+StablePaint.layers+i,by unfold length; omega⟩
  have v : StrictMono x := fun _ _ h => h
  have w : StrictMono y := by intro i j h; simp [y,h]
  intro Q d i
  obtain ⟨l,s⟩ := hits d (f ∘ x) (f.strictMono.comp v) (fun _ => t _)
  obtain ⟨j,r⟩ := hits d (f ∘ y) (f.strictMono.comp w) (fun _ => t _)
  refine ⟨_,t (x l),_,t (y j),f.strictMono ?_,f.strictMono ?_,s,r⟩
  · show l.val < b+1+i.val
    omega
  show b+1+i.val < b+1+StablePaint.layers+j.val
  omega

end
end Voronoi.MiddleLayers
