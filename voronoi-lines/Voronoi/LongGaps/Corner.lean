import Voronoi.Dash.Ends

/-!
# Multiplicative separation of successive intervals at a common vertex
-/

namespace Voronoi.LongGaps

open Finset Fast Compression Chase Sprint Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

theorem turn (u : Rich V h M C) (up : Uphill α h C) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = C) (z : Turn V S P a e f g)
    (b : high p a i e) (l : i+3 ≤ h) : span p a (i+1) e < 3*span p (!a) i g := by
  have t : i < h := by omega
  have y {x} (m : x ∈ S) := u.alternate (d _ m) t
    (((imitate (d _ z.first) (d _ m)).sign t.le).mp b)
  have more := u.alternate (d _ z.first) (show i+1 < h by omega) (y z.first)
  rw [Bool.not_not] at more
  have v := last_increment s z (show i+1 < h by omega) more (y z.middle) (y z.last)
  have w := u.comparable up (d _ z.first) s z.first (y z.first) l
  have x := u.comparable up (d _ z.last) s z.last (a:=!a)
    (by simpa using ((imitate (d _ z.first) (d _ z.last)).sign (a:=a) t.le).mp b)
    (show i+2 ≤ h by omega)
  omega

theorem pair (u : Rich V h M C) (up : Uphill α h C) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = C) (k : Supported V S T P)
    (m : e ∈ T) (n : f ∈ T) (eq : V (!a) e = V (!a) f) (x : P e f)
    (b : high p a i e) (l : i+3 ≤ h) :
    4*span p a (i+1) e < span p a (i+1) f := by
  obtain ⟨g,y,w,t⟩ := k.2 _ n a
  have z : Turn V S P a e f g := ⟨k.1 m,k.1 n,y,eq,w,x,t⟩
  have g₁ := ((imitate (d _ z.first) (d _ y)).sign (show i ≤ h by omega)).mp b
  have g₂ := u.alternate (d _ y) (show i < h by omega) g₁
  have g₃ := u.comparable up (d _ y) s y (a:=!a) (by simpa using g₁)
    (show i+2 ≤ h by omega)
  have g₄ := u.comparable up (d _ y) s y g₂ l
  have g₅ := u.fast up (d _ y) (i:=i+1) l
  rw [span_same s z.middle y w (show i+1 < h by omega)]
  have g₆ := turn u up s d z b l
  omega

end
end Voronoi.LongGaps
