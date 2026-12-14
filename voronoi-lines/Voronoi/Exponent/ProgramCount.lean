import Voronoi.Exponent.Terminal

/-!
# A specification of the graph classes

At an early stop use the actual pair from the mark, and its code.
The edge count pays for the codes available to an incident label.
A finished succession of stages supplies the entire partition plan.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ι ν κ : Type*} {V : Finset α} {A : α × α → Finset ι}
variable {p : Traces ι ν} {h B R b L q : ℕ}

namespace Program

variable (f : ∀ e, Stage p (A e) h B R b)
variable (code : (ℕ × ν) → α × α → κ)

/-- An actual stored edge, in either order. -/
def recorded (u : ℕ × ν) (c : κ) (x y : α) : Prop :=
  ∃ e : α × α, ∃ i ∈ A e, (f e).stop i < h ∧ p.atDepth ((f e).stop i) i = u ∧
    code u e = c ∧ ((x,y) = e ∨ (y,x) = e)

theorem recorded_simple (diff : ∀ e, ∀ _i ∈ A e, e.1 ≠ e.2)
    (u : ℕ × ν) (c : κ) : Layers.Simple (recorded f code u c) := by
  constructor
  · rintro x y ⟨e,i,hi,lt,addr,tag,edge⟩
    exact ⟨e,i,hi,lt,addr,tag,edge.symm⟩
  · rintro x ⟨e,i,hi,_,_,_,a|a⟩ <;> subst e <;> exact diff _ _ hi rfl

variable [DecidableEq α]

def from_stops
    (available : (ℕ × ν) → α → Finset κ)
    (diff : ∀ e, ∀ _i ∈ A e, e.1 ≠ e.2)
    (budget : ∀ u x, (available u x).card ≤ L)
    (active : ∀ u e, ∀ i ∈ A e, (f e).stop i < h → p.atDepth ((f e).stop i) i = u →
      code u e ∈ available u e.1 ∧ code u e ∈ available u e.2)
    (excluded : ∀ u c, ¬ Layers.Model (recorded f code u c) V q) :
    Program V A p κ q h L B R b where
  route := f
  G := recorded f code
  available := available
  classes := by
    refine ⟨recorded_simple f code diff,excluded,budget,?_⟩
    rintro u c x y ⟨e,i,hi,lt,addr,rfl,a|a⟩ <;> subst e
    · exact (active u _ i hi lt addr).1
    · exact (active u _ i hi lt addr).2
  listed e i hi lt := ⟨_,e,i,hi,lt,rfl,rfl,.inl rfl⟩

end Program

section CountMarks

variable [LinearOrder α] [DecidableEq ν] {M : Finset (Finset α)}
variable {T : Tree α ν} {k : ℕ}

def Program.toPlan (r : Program V (occurrences M) T κ q h L B R b)
    (fin : r.Finished) (marks : ∀ S ∈ M, S ⊆ V ∧ S.card = k+2) :
    Plan V M T κ k q L B R h b where
  stop e := (r.route e).stop
  paid e := (r.route e).paid
  G := r.G
  available := r.available
  marks := marks
  branches e _ := (r.route e).next
  depth S hs e he := (r.route e).depth S (mem_occurrences.mpr ⟨hs,he⟩)
  budget S hs e he := (r.route e).cost S (mem_occurrences.mpr ⟨hs,he⟩)
  listed S hs e he := r.listed e S (mem_occurrences.mpr ⟨hs,he⟩)
    (fin e S (mem_occurrences.mpr ⟨hs,he⟩))
  classes := r.classes

/-- Finite bound before absorption in n^ε. -/
theorem Program.count (r : Program V (occurrences M) T κ q h L B R b)
    (fin : r.Finished) (marks : ∀ S ∈ M, S ⊆ V ∧ S.card = k+2)
    {X : ℕ} (px : 1 ≤ X) (size : V.card ≤ X^q) (pb : 0 < B) :
    M.card ≤ (support M).card * ((R+2)^h * B^(b+2)) *
      ((k+2) * ((h+1) * (L * (4*(8*X)^3))))^k := by
  let g := r.toPlan fin marks
  exact Count.marks g.classes px size (support M) g.copies k (h+1) B R h (b+1) M
    pb (g.replicate pb) (T.ancestor_bound M h)
    (fun S hs => ⟨(marks _ hs).2,_,g.subset hs,g.stored hs⟩)

end CountMarks

end Voronoi.Exponent.Count
