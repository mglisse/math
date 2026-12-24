import Voronoi.Fast.Color

/-!
# Each selection costs a factor of three in the size of the test
-/

namespace Voronoi.Fast

open Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {Y : Track α} {Z : Bool → ℕ → α → α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {D : ι → α → ℕ}
variable {N B A : ℕ}

def Safe (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (N k h M : ℕ) :=
  Checked E W N k (fun i S => Proper V S (D i) h M)

def Trails (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (Z : Bool → ℕ → α → α) (N k h H M : ℕ) :=
  Checked E W N k (fun i S => ∃ T,
    Paths V S T (earlier (D i)) Z h ∧ Clear V T (earlier (D i)) (D i) H M)

theorem Safe.begin (p : Safe V E W D N k h M) :
    Trails V E W D (fun _ _ => id) N k 0 h M := by
  intro S s sz U t w
  obtain ⟨i,m,l⟩ := p _ s sz _ t w
  exact ⟨i,m,S,trivial ..,l.clear⟩

theorem Trails.add (p : Trails V E W D Z (3*N) k h H M)
    (sub : U ⊆ W) (l : Later V E F U (fun i => earlier (D i)) R) :
    Trails V F U D (extend R Z) N k (h+1) H M := by
  intro S s sz W' t w
  obtain ⟨i,m,T,z,c⟩ := p _ (l.contains s) ((expanded_size ..).trans (Nat.mul_le_mul_left 3 sz))
    W' (t.trans sub) w
  exact ⟨i,m,T,grow l (t m) s z,c⟩

theorem Trails.done (p : Trails V E W D Z N k (h+1) (h+1) M) :
    Tested V E W N k (fun i => earlier (D i)) (fun i => record (D i) Z) h M := by
  intro S s sz U t w
  obtain ⟨i,m,T,z,c⟩ := p _ s sz _ t w
  exact ⟨i,m,rules z c⟩

theorem Safe.sub (p : Safe V E W D N k h M) (l : U ⊆ W) (s : F ⊆ E) :
    Safe V F U D N k h M :=
  Checked.sub p s l le_rfl

end
end Voronoi.Fast
