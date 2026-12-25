import Voronoi.MiddleLayers.Times

/-!
# A different exceptional set for each pair of arms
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

def Checks (V : Bool → α × α → β) (E : Finset (α × α)) (P : α × α → α × α → Prop)
    (I : Finset ι) (p : α × α → Form) (t : ι → α × α → ℝ) (k b : ℕ) :=
  ∀ z ∈ E, ∀ ⦃e f a n⦄, Face V (near E z (radius k)) P n a e f → n ≤ k+11 →
    Hits I b fun i => value (p e) (t i z) < value (p f) (t i z)

omit [LinearOrder ι] in
theorem Checks.sub (q : Checks V E P I p t k b) (d : F ⊆ E) (w : J ⊆ I) :
    Checks V F P J p t k b := by
  intro z a e f r n h l B y m
  have v : near F z (radius k) ⊆ near E z (radius k) :=
    fun _ c => mem_near.mpr ((mem_near.mp c).sub d)
  exact q z (d a) (h.mono v) l B (y.trans w) m

end
end Voronoi.MiddleLayers
