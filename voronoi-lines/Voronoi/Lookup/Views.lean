import Voronoi.Lookup.Read

/-!
# The three-row counting rule
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {ρ : γ → Type} {F : ∀ a, Family u α (ρ a)} {p r₀ r₁ : γ}

theorem shared
    (short : ∀ ⦃i j⦄, (F p).row i = (F p).row j → u i = u j → i = j)
    (two : ∀ ⦃r s⦄, s ≠ r → ∀ ⦃i j⦄, (F r).row i = (F r).row j →
      (F s).row i = (F s).row j → i = j)
    (share : ∀ r a i, ∃ s, s ≠ r ∧ ∃ c, vertex (F r) a i = vertex (F s) c i ∧
      (F r).tree (vertex (F r) a i) = (F s).tree (vertex (F s) c i)) :
    Triangle F p := by
  refine ⟨short,two,?_⟩
  intro r a i
  obtain ⟨s,n,c,e,k⟩ := share r a i
  refine ⟨s,n,c,e,?_⟩
  intro j eq l
  exact ⟨l,by rw [k]; exact (same c eq l).2⟩

def cost (a L : ℕ) := reads a (2*fee L)

open Agreement

theorem cost_bound (a) {l : ℕ → ℕ} (p : Bound r l) :
    Bound r (fun h => cost a (l h)) := by
  have x : Bound r (fun h => 2 * fee (l h)) :=
    (Bound.const 2).mul ((Bound.const 4).mul
      (((Bound.const 4).mul ((Bound.const 2).mul p)).add (Bound.const 2)))
  exact x.add ((Bound.const (a*a*2)).mul (x.mul x))

variable [Fintype γ] [Fintype ι] [LinearOrder ι] [∀ a, Fintype (ρ a)]
variable [Fintype α] [Nonempty ι]

theorem Triangle.count (g : Triangle F p) (rows : ∀ s, Fintype.card (ρ s) ≤ M)
    (pr : ∀ s, (F s).Priced L) :
    Fintype.card ι ≤ cost (Fintype.card γ) L * M := by
  let z := fun s => Classical.choice (view (pr s))
  exact covered z g rows

/-- Rule A, with one family for each pair of roles and arbitrary parallel rows. -/
theorem ruleA (g : Triangle F p) (rows : ∀ s, Fintype.card (ρ s) ≤ M)
    (vert : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (m : M ≤ 2^h)
    (test : ∀ s, (F s).Test b Joint.copies C) (r : ℕ) :
    Fintype.card ι ≤ cost (Fintype.card γ) (Joint.price b r h C) * M :=
  g.count rows (fun s => (test s).priced vert ((rows s).trans m) card r)

end
end Voronoi.Lookup
