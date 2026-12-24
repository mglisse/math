import Voronoi.Interleave.Steps

/-!
# No fast walk on any tested set
-/

namespace Voronoi.Interleave

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Scene β h}

theorem together (d : Order o (V false) (V true) S T τ)
    (u : Arm V S (ascend (length o V)) e a n f)
    (v : Arm V S (ascend (length o V)) e (!a) n g) :
    Meeting o V T (role a n) f g := by
  induction n generalizing f g with
  | zero =>
    rw [u.zero,v.zero]
    unfold Meeting
    split <;> exact d.initial u.root
  | succ n ih =>
    obtain ⟨x,b,l,p⟩ := u.prev
    obtain ⟨y,c,r,q⟩ := v.prev
    rw [toggle]
    rw [opposite] at r
    exact advance d (ih b c) ⟨b.last,u.last,by simpa using l,p⟩ ⟨c.last,v.last,r,q⟩

theorem distinct (up : Up o (V false) (V true) S)
    (s : SimplePair (V false) (V true) S) (m : e ∈ S) (n : f ∈ S)
    (eq : V a e = V a f) (ne : e ≠ f) : length o V e ≠ length o V f := by
  intro t
  have x := up m
  have y := up n
  unfold length span at t
  apply ne
  cases a
  · exact s m n eq (o.inj (by rw [eq] at x t; omega))
  exact s m n (o.inj (by rw [eq] at x t; omega)) eq

theorem clear (d : Order o (V false) (V true) S T τ)
    (s : SimplePair (V false) (V true) S) (H : ℕ) :
    Proper V S (length o V) H (2^h) := by
  refine ⟨fun e _ => (Nat.sub_le _ _).trans (o.cap _).le,
    fun _ _ _ m n => distinct (fun _ x => d.up (d.sub x)) s m n,?_⟩
  intro n e a f g _ u v
  obtain ⟨y,c,r,q⟩ := v.prev
  rw [opposite] at r
  exact pass d (together d u c) u.last ⟨c.last,v.last,r,q⟩

end
end Voronoi.Interleave
