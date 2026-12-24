import Voronoi.Lookup.Leaves

/-!
# Finding a retained row for the earliest direction
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {ρ : γ → Type} {F : ∀ a, Family u α (ρ a)} {p r₀ r₁ : γ}

/-- Any two rows determine a mark. At the distinguished row p
the time and row already determine the mark. The two rows using
a given vertex agree on which earlier marks are linked to it. -/
structure Triangle (F : ∀ a, Family u α (ρ a)) (p : γ) : Prop where
  short : ∀ ⦃i j⦄, (F p).row i = (F p).row j → u i = u j → i = j
  two : ∀ ⦃r s⦄, s ≠ r → ∀ ⦃i j⦄, (F r).row i = (F r).row j →
    (F s).row i = (F s).row j → i = j
  share : ∀ r a i, ∃ s, s ≠ r ∧ ∃ c, vertex (F r) a i = vertex (F s) c i ∧
    ∀ j, (F s).row j = (F s).row i → u j ≤ u i →
      (F r).Linked (vertex (F r) a i) j i

variable [Fintype γ] [Fintype ι] [LinearOrder ι] [∀ a, Fintype (ρ a)]
variable (z : ∀ a, View (F a) L)

def readAt (r s : γ) (c : Bool) (j : ι) :=
  (z r).out (vertex (F s) c j) j

def found (r s : γ) (c : Bool) :=
  univ.filter fun i => s ≠ r ∧ (F r).row i ∈ readAt z r s c ((z s).start i)

theorem recover (g : Triangle F p) (i : ι) :
    i ∈ univ.image (z p).start ∨ ∃ r s c, i ∈ found z r s c := by
  obtain ⟨r,_,first⟩ := exists_min_image univ (fun r => u ((z r).start i))
    ⟨p,mem_univ _⟩
  rcases ((z r).low i).eq_or_lt with l|l
  · have eq : u ((z p).start i) = u i :=
      le_antisymm ((z p).low i) (l.symm.trans_le (first p (mem_univ _)))
    exact .inl (mem_image.mpr ⟨i,mem_univ _,g.short ((z p).used i) eq⟩)
  obtain ⟨s,ne,c,v,y⟩ := g.share r ((z r).dir i) i
  have a := (z r).seen i ((z s).start i) l (first s (mem_univ _))
    (y _ ((z s).used i) ((z s).low i))
  refine .inr ⟨r,s,c,mem_filter.mpr ⟨mem_univ _,ne,?_⟩⟩
  rw [v] at a
  simpa only [readAt,vertex,(z s).used] using a

end
end Voronoi.Lookup
