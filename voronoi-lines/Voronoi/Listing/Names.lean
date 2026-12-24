import Voronoi.Listing.Order
import Voronoi.Heavy.Tickets
import Voronoi.Runs.Erase

/-!
# One name per maximal occurrence, even for overlapping paths
-/

namespace Voronoi.Listing

open Finset Heavy Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ} {f : γ → ℕ}

theorem Blocks.inj (o : Blocks univ f) : Function.Injective f :=
  fun _ _ h => le_antisymm
    (o.between (mem_univ _) (mem_univ _) (mem_univ _) le_rfl h.le h.ge)
    (o.between (mem_univ _) (mem_univ _) (mem_univ _) le_rfl h.ge h.le)

theorem Blocks.down (o : Blocks univ f) (h : v ≤ w) : f v ≤ f w :=
  o.mono (mem_univ _) (mem_univ _) h

theorem Blocks.span (o : Blocks univ f) (q : v ≤ t) (l : f v ≤ f w) (r : f w ≤ f t) :
    v ≤ w := o.between (mem_univ _) (mem_univ _) (mem_univ _) q l r

theorem Blocks.reflect (o : Blocks univ f) (τ : Forest γ) (l : v ≤ t) (r : w ≤ t)
    (z : f v < f w) : v < w :=
  lt_of_le_not_ge ((τ l r).resolve_right (fun k => z.not_ge (o.down k)))
    (fun k => z.not_ge (o.down k))

abbrev Name (α γ : Type) := (α × γ) × (α × γ)
abbrev pair (a : Name α γ) := Runs.edge Prod.fst a
abbrev tip (a : Name α γ) := a.1.2

def Terminal (E : γ → Finset (α × α)) (e : α × α) (t : γ) :=
  e ∈ E t ∧ ∀ w, t ≤ w → e ∈ E w → w ≤ t

def names (E : γ → Finset (α × α)) : Finset (Name α γ) :=
  univ.filter fun a => a.1.2 = a.2.2 ∧ Terminal E (pair a) (tip a)

variable {a c : Name α γ}

theorem mem_names : a ∈ names E ↔ a.1.2 = a.2.2 ∧ Terminal E (pair a) (tip a) :=
  mem_filter.trans ⟨fun z => z.2,fun z => ⟨mem_univ _,z⟩⟩

theorem unique (u : a ∈ names E) (v : c ∈ names E) (k : pair a = pair c)
    (h : tip a = tip c) : a = c := by
  have h₁ := congrArg Prod.fst k
  have h₂ := congrArg Prod.snd k
  refine Prod.ext (Prod.ext h₁ h) (Prod.ext h₂ ?_)
  exact (mem_names.mp u).1.symm.trans (h.trans (mem_names.mp v).1)

theorem names_bound (r : Cover E U p L) : (names E).card ≤ U.card := by
  choose i m l d using fun a : names E => r.cover _ _ (mem_names.mp a.2).2.1
  rw [← card_attach]
  refine card_le_card_of_injOn i (fun a _ => m a) ?_
  intro a _ c _ e
  have k := (d a).symm.trans ((congrArg p e).trans (d c))
  have g : tip a.val ≤ tip c.val ∨ tip c.val ≤ tip a.val :=
    r.chain _ (m a) _ (l a) _ (e.symm ▸ l c)
  apply Subtype.ext
  apply unique a.2 c.2 k
  rcases g with h|h
  · exact h.antisymm ((mem_names.mp a.2).2.2 _ h (k.symm ▸ (mem_names.mp c.2).2.1))
  exact ((mem_names.mp c.2).2.2 _ h (k ▸ (mem_names.mp a.2).2.1)).antisymm h

/-- Use the next maximal occurrence in the list. -/
def Use (E : γ → Finset (α × α)) (f : γ → ℕ) (a : Name α γ) (v : γ) :=
  pair a ∈ E v ∧ v ≤ tip a ∧
  ∀ t, Terminal E (pair a) t → f v ≤ f t → f (tip a) ≤ f t

theorem assign (o : Blocks univ f) (m : e ∈ E v) :
    ∃ a ∈ names E, pair a = e ∧ Use E f a v := by
  let S := univ.filter fun u => v ≤ u ∧ e ∈ E u
  obtain ⟨u,i,g⟩ := exists_maximal (show S.Nonempty from
    ⟨v,mem_filter.mpr ⟨mem_univ _,le_rfl,m⟩⟩)
  obtain ⟨k,y⟩ := (mem_filter.mp i).2
  let T := univ.filter fun t => v ≤ t ∧ Terminal E e t
  have h : T.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,k,y,
    fun w a l => g (mem_filter.mpr ⟨mem_univ _,k.trans a,l⟩) a⟩⟩
  obtain ⟨t,z,d⟩ := exists_min_image T f h
  obtain ⟨s,b⟩ := (mem_filter.mp z).2
  refine ⟨((e.1,t),(e.2,t)),mem_names.mpr ⟨rfl,b⟩,rfl,m,s,?_⟩
  intro w l r
  change f t ≤ f w
  exact le_of_not_gt fun q => q.not_ge (d _ (mem_filter.mpr
    ⟨mem_univ _,o.span s r q.le,l⟩))

def steps (E : γ → Finset (α × α)) (f : γ → ℕ) (a : Name α γ) :=
  (univ.filter (Use E f a)).image f

omit [Fintype α] in
theorem mem_steps {i : ℕ} : i ∈ steps E f a ↔ ∃ v, Use E f a v ∧ f v = i := by
  simp [steps]

theorem before (o : Blocks univ f) (u : a ∈ names E) (k : pair a = pair c)
    (h : f (tip a) < f (tip c)) : Runs.Before (steps E f a) (steps E f c) := by
  intro i hi j hj
  obtain ⟨v,l,rfl⟩ := mem_steps.mp hi
  obtain ⟨w,r,rfl⟩ := mem_steps.mp hj
  apply lt_of_le_of_lt (o.down l.2.1)
  exact lt_of_not_ge fun g => h.not_ge (r.2.2 _ (k ▸ (mem_names.mp u).2) g)

theorem disjoint (o : Blocks univ f) :
    Runs.DisjointRuns Prod.fst (names E) (steps E f) := by
  intro a ha c hc k n
  rcases lt_trichotomy (f (tip a)) (f (tip c)) with h|h|h
  · exact .inl (before o ha k h)
  · exact (n (unique ha hc k (o.inj h))).elim
  exact .inr (before o hc k.symm h)

end
end Voronoi.Listing
