import Voronoi.Pace.Select

/-!
# Distant comparisons on a test chosen before the layer
-/

namespace Voronoi.Pace

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {N B A : ℕ} {U W : Finset ι}
variable {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {Z : Bool → ℕ → α → α} {L R : Bool → α → α}
variable {Q : ι → Finset α → Prop}
variable {Y : ι → Track α} {G : Palette 4}

def Inspect (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (Y : ι → Track α) (N k h M : ℕ) :=
  Checked E W N k (fun i S => Along V S (earlier (D i)) (Y i) (2*4) M (h+2))

theorem inspect (v : Extra V E W (fun i => earlier (D i))
    (fun i S => Proper V S (D i) (h+11) M) Z N k 9) :
    Inspect V E W D (fun i => record (D i) Z) N k h M := by
  intro S s sz U t p
  obtain ⟨i,m,T,a,b⟩ := v _ s sz _ t p
  exact ⟨i,m,aligned a b.clear⟩

theorem Inspect.sub (v : Inspect V E W D Y N k h M) (s : F ⊆ E) (l : U ⊆ W) :
    Inspect V F U D Y N k h M := Checked.sub v s l le_rfl

theorem Inspect.localRules (v : Inspect V E W D Y N k h M) :
    Tested V E W N k (fun i => earlier (D i)) Y (2*4) M := by
  intro S s sz U t p
  obtain ⟨i,m,d⟩ := v _ s sz _ t p
  exact ⟨i,m,d.localRules⟩

end
end Voronoi.Pace
