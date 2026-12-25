import Voronoi.WalkFees.Edges

/-!
# The price of locally consistent palettes is independent of the range of colors
-/

namespace Voronoi.WalkFees

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts WalkLabels
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

variable {ι : Type} [Fintype ι] {D : ι → α × α → α × α → ℕ}
variable {L : ι → α × α → Slopes.Form} {z₀ : ι → α × α → ℝ}

theorem classified [Nonempty ι]
    (w : Refines V) (u : Tournament fun _ : Unit => P) (h : 2*E.card ≤ Towers.tower r)
    (b : ∀ i, Exact E (D i) (L i) (z₀ i))
    (clear : ∀ i z, z ∈ E → Clear V (near E z (radius (11*r+1))) P (D i z) (11*r+1+11) M)
    (ok : ∀ S Z, Paths V S E P Z 9 → ∀ e ∈ S, ∃ i A, Accept E (11*r+1) M Z (D i) A e) :
    ThinAt V E (price (Fintype.card ι) r) := by
  unfold price
  rw [← Fintype.card_prod]
  have pc := pos r
  refine nine u (by positivity) ?_
  intro S Z s
  refine choose_class (fun i : ι × Palette 4 => Accept E (11*r+1) M Z (D i.1) i.2) ?_ ?_
  · intro e m
    obtain ⟨i,A,t⟩ := ok S Z s e m
    exact ⟨(i,A),t⟩
  rintro ⟨i,A⟩ F f x
  have good : Test V E F P Z A (D i) (11*r+1) M := by
    refine ⟨w,fewer s f,clear i,?_⟩
    intro z _ e j
    obtain ⟨y,d⟩ := WalkCharts.mem.mp j
    exact x e y z (mem_near.mpr d.flip)
  exact same good (b i) h u

end
end Voronoi.WalkFees
