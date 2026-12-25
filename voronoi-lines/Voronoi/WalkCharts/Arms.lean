import Voronoi.WalkCharts.Links

/-!
# Localizing the two arms from either end
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

theorem arm (s : S ⊆ E) (w : Refines V) (q : Arm V S P e a n f)
    (t : Steps E z m e) (l : m+n ≤ h) : Arm V (patch E z h S) P e a n f := by
  induction q generalizing m with
  | start y => exact .start (mem.mpr ⟨y,t.long l⟩)
  | step y v b p ih =>
    exact .step (mem.mpr ⟨y,t.long (by omega)⟩) v b
      (ih (.next t (w v) (s p.root)) (by omega))

theorem ends_close (s : S ⊆ E) (w : Refines V) (q : Face V S P n a e f) :
    Steps E e (n+(n+1)) f := by
  obtain ⟨_,_,u,v,_⟩ := q
  exact (through s w u).flip.join (through s w v)

/-- Radius needed around each sample to contain both arms. -/
def core (k : ℕ) := 4*k+6

theorem localize (s : S ⊆ E) (w : Refines V) (q : Face V S P n a e f)
    (l : n ≤ k) (t : Steps E z (2*k+4) e ∨ Steps E z (2*k+4) f) :
    Face V (patch E z (core k) S) P n a e f := by
  obtain ⟨g,b,u,v,rfl⟩ := q
  have p : Steps E z (2*k+4+(n+1)) g := by
    rcases t with x|x
    · exact (x.join (through s w u).flip).long (by omega)
    exact x.join (through s w v).flip
  unfold core
  exact .of_arms (arm s w u p (by omega)) (arm s w v p (by omega))

end
end Voronoi.WalkCharts
