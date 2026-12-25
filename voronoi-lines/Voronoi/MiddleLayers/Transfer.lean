import Voronoi.MiddleLayers.Local

/-!
# One common middle interval for every pair of arms on every chart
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

theorem interpolate (s : Times E I t (reach k)) (q : Checks V E P I p t k b)
    (l : length b ≤ I.card) :
    ∃ r : Fin StablePaint.layers → ι, StrictMono r ∧ (∀ i, r i ∈ I) ∧
      LocalOrder V E P p (t ∘ r) k := by
  obtain ⟨r,d,u,v⟩ := surround l
  refine ⟨r,d,u,fun _ a => s.order a d u,?_⟩
  intro i z a e f o n w m
  obtain ⟨x,g,y,h,lt,gt,b,c⟩ := v _ (q z a w m) i
  exact between (s.point a g (u i) lt).le (s.point a (u i) h gt).le b c

end
end Voronoi.MiddleLayers
