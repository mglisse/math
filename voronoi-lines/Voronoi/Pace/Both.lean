import Voronoi.Pace.Enlarge

/-!
# Every new test inherits the old exception bound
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

def next (Y : ι → Track α) (M : ℕ) (G : Palette 4) (i : ι) := color 4 M G (Y i)

theorem both (u : Plentiful V 4 M G) (v : Extra V E W (fun i => earlier (D i))
    (covered V D Y G h M) Z N k 3) : Safe V E W (next Y M G) N k h (limit M) := by
  intro S s sz U t p
  obtain ⟨i,m,T,a,X,x,y,z,w⟩ := v _ s sz _ t p
  exact ⟨i,m,compression u le_rfl x (three a) y z w⟩

def Reduce (V : Bool → α → β) (ι : Type) (N k h M B A : ℕ) :=
  ∀ E (W : Finset ι) D, Safe V E W D N k h M → B < W.card → ThinAt V E A

variable [Fintype ι]

theorem last_three (u : Plentiful V 4 M G)
    (v : Checked E W (tests N 3) k (covered V D Y G h M))
    (many : budget B 3 < W.card) (done : Reduce V ι N k h (limit M) B A) :
    ThinAt V E (price (Fintype.card ι) A 3) :=
  select (wins D) v many fun _ _ _ l => done _ _ _ (both u l)

end
end Voronoi.Pace
