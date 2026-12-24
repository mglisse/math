import Voronoi.Compression.Logs

/-!
# Comparing scores at two different vertices on the same side
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

variable {c : Stamp h}

def Supported (V : Bool → α → β) (S T : Finset α) (P : α → α → Prop) :=
  T ⊆ S ∧ ∀ e ∈ T, ∀ a, ∃ f ∈ S, V a e = V a f ∧ P e f

theorem Rich.twice (u : Rich V h M c) (up : Uphill α h c) (d : stamp h p e = c)
    (s : Rules V S P p h M) (m : e ∈ S) (b : high p (!a) i e) (l : i+4 ≤ h) :
    score h p a i e < score h p a (i+2) e := by
  have y := u.alternate d (show i < h by omega) b
  have w := u.edge up d s m y l
  rw [Bool.not_not] at w
  exact (u.edge up d s m b (by omega)).trans w

theorem Rich.pair (u : Rich V h M c) (up : Uphill α h c) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = c) (k : Supported V S T P)
    (m : e ∈ T) (n : f ∈ T) (eq : V (!a) e = V (!a) f) (x : P e f)
    (b : high p a i e) (l : i+3 ≤ h) :
    score h p a (i+1) e < score h p a (i+1) f := by
  obtain ⟨g,y,w,t⟩ := k.2 _ n a
  have z : Turn V S P a e f g := ⟨k.1 m,k.1 n,y,eq,w,x,t⟩
  have g₁ := ((imitate (d _ z.first) (d _ y)).sign (show i ≤ h by omega)).mp b
  have g₂ := u.edge up (d _ y) s y (a:=!a) (by simpa using g₁) l
  rw [Bool.not_not,← score_same s z.middle y w (show i+1 < h by omega)] at g₂
  exact (u.turn up s d z b l).trans g₂

theorem Rich.outer (u : Rich V h M c) (d : stamp h p e = c)
    (l : i < h) (b : ¬high p a i e) : high p a (i+1) e := by
  have y := u.alternate d l ((u.different d l.le).resolve_left b)
  rwa [Bool.not_not] at y

theorem Rich.agree (u : Rich V h M c) (d : stamp h p e = c) (d' : stamp h q f = c)
    (l : i < h) : high p a i e ↔ high q (!a) (i+1) f := by
  rw [← (imitate d d').sign (i:=i+1) l]
  refine ⟨u.alternate d l,fun b => ?_⟩
  have y := u.preceding d l b
  rwa [Bool.not_not] at y

end
end Voronoi.Compression
