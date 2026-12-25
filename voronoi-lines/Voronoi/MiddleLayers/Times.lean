import Voronoi.MiddleLayers.Between

/-!
# Heights ordered only on short walks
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

def Times (E : Finset (α × α)) (I : Finset ι) (t : ι → α × α → ℝ) (h : ℕ) :=
  ∀ z ∈ E, ∀ ⦃i j⦄, i ∈ I → j ∈ I → i < j →
    ∀ x ∈ near E z h, ∀ y ∈ near E z h, t i x < t j y

theorem Times.mono (s : Times E I t h) (d : F ⊆ E) (w : J ⊆ I) (l : m ≤ h) :
    Times F J t m := by
  intro z a i j u v b x c y f
  exact s z (d a) (w u) (w v) b x (mem_near.mpr (((mem_near.mp c).sub d).long l))
    y (mem_near.mpr (((mem_near.mp f).sub d).long l))

theorem Times.point (s : Times E I t h) (a : z ∈ E) (u : i ∈ I) (v : j ∈ I) (l : i < j) :
    t i z < t j z :=
  s z a u v l z (OffsetWalks.same a) z (OffsetWalks.same a)

theorem Times.order (s : Times E I t h) (a : z ∈ E)
    {r : Fin StablePaint.layers → ι} (d : StrictMono r) (u : ∀ j, r j ∈ I) :
    Ordered (near E z h) (t ∘ r) :=
  fun _ _ l => s z a (u _) (u _) (d l)

end
end Voronoi.MiddleLayers
