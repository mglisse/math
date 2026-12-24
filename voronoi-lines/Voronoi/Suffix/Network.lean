import Voronoi.Suffix.Rows

/-!
# The hypotheses of the two counting rules
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem two (z : f.trio.Valid univ) {a b : Role} (h : a ≠ b)
    (x : f.name a i = f.name a j) (y : f.name b i = f.name b j) : i = j := by
  apply z.1 (mem_univ i) (mem_univ j)
  have w := f.know x
  have n := f.know y
  have k : f.trio.x i = f.trio.x j ∧ f.trio.y i = f.trio.y j ∧
      f.trio.z i = f.trio.z j := by
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;>
      simp [Trio.pair,Trio.atEnd,Trio.short,Trio.long] at w n h <;> tauto
  rw [Trio.labels,Trio.labels,k.1,k.2.1,k.2.2]

theorem triangle (z : f.trio.Valid univ)
    (key : ∀ i j, f.name none i = f.name none j → u i = u j → i = j) :
    Triangle (f.family u) none := by
  refine Lookup.shared (fun i j e n => key i j (f.named.mp e) n) ?_ ?_
  · intro r s a i j x y
    exact f.two z a (f.named.mp y) (f.named.mp x)
  intro r a i
  obtain ⟨p,h,c,x⟩ := f.shared r a i
  refine ⟨p,h,c,?_,?_⟩
  · rw [f.vert,f.vert,x]
  rw [f.vert,f.vert,x]
  rfl

def long (u : ι → ℕ) (e : Bool) := f.family u (some e)

theorem recover (z : f.trio.Valid univ) : Deadline.Recover (f.long u) := by
  intro a i j x y
  exact f.two z (show some a ≠ some (!a) by cases a <;> decide)
    (f.named.mp x) (f.named.mp y)

theorem common (u : ι → ℕ) (a b : Bool) (i : ι) :
    vertex (f.long u a) true i = vertex (f.long u b) true i := by
  rw [long,long,f.vert,f.vert]
  rfl

theorem by_color {color : ι → κ} (g : f.trio.Local univ color D)
    (p : units univ f.trio.short color ≤ M) :
    Deadline.ByColor (f.long u) color M D :=
  Deadline.by_color g p (fun _ _ _ l => f.know (f.named.mp l))

end Board

end
end Voronoi.Suffix
