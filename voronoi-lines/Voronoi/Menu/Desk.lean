import Voronoi.Rounding.Flow

/-!
# Demands with two possible answers
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

/-- A record, or access to a particular row at a particular slot. -/
abbrev Atom (κ β ι : Type) := κ ⊕ (β × ι)

def Meets (ask : Atom κ β ι → Atom κ β ι → Prop)
    (keep : κ → Prop) (live : β → ι → Prop) :=
  ∀ a b, ask a b → Sum.elim keep (Function.uncurry live) a ∨
    Sum.elim keep (Function.uncurry live) b

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

def Seen (v : β → α) (A : β → Finset ι) (P : α → Finset ι) (e : β) (i : ι) :=
  ∃ j ∈ A e, i ∈ window (P (v e)) j

def Suitable (v : β → α) (ask : Atom κ β ι → Atom κ β ι → Prop)
    (R : Finset κ) (A : β → Finset ι) (P : α → Finset ι) :=
  Meets ask (· ∈ R) (Seen v A P)

abbrev Plans (v : β → α) (ask : Atom κ β ι → Atom κ β ι → Prop) :=
  {s : Finset κ × (β → Finset ι) × (α → Finset ι) // Suitable v ask s.1 s.2.1 s.2.2}

namespace Plans

variable (J : Plans v ask)

def records := J.val.1
def tickets := J.val.2.1
def marks := J.val.2.2

def item (z : κ) : ℝ := if z ∈ J.records then 1 else 0
def live (e : β) (i : ι) : ℝ := if Seen v J.tickets J.marks e i then 1 else 0
def score : Atom κ β ι → ℝ := Sum.elim J.item (Function.uncurry J.live)

theorem score_eq (a) : J.score a = if Sum.elim (· ∈ J.records)
    (Function.uncurry (Seen v J.tickets J.marks)) a then 1 else 0 := by
  rcases a with z|⟨e,i⟩ <;> simp [score,item,live]

theorem nonneg (a) : 0 ≤ J.score a := by
  rw [score_eq]
  split <;> simp

theorem answers {a b} (h : ask a b) : 1 ≤ J.score a + J.score b := by
  have x := J.property a b h
  change Sum.elim (· ∈ J.records) (Function.uncurry (Seen v J.tickets J.marks)) a ∨
    Sum.elim (· ∈ J.records) (Function.uncurry (Seen v J.tickets J.marks)) b at x
  rcases x with l|l
  · rw [J.score_eq a,if_pos l]
    exact le_add_of_nonneg_right (J.nonneg b)
  · rw [J.score_eq b,if_pos l]
    exact le_add_of_nonneg_left (J.nonneg a)

end Plans

end
end Voronoi.Menu
