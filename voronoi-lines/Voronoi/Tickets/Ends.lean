import Voronoi.Tickets.Calendar

/-!
# The two actual observations at the ends of a served interval
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [LinearOrder τ]

/-- Choose one earliest observation in each fiber, breaking ties once per fiber. -/
theorem first (I : Finset ι) (f : ι → β) (p : ι → τ) :
    ∃ r : ι → ι, Knows I f r ∧
      ∀ i ∈ I, r i ∈ I ∧ f (r i) = f i ∧ p (r i) ≤ p i := by
  rcases I.eq_empty_or_nonempty with z|⟨t,_⟩
  · subst I
    exact ⟨id,by simp [Knows],by simp⟩
  have pick (x : β) : ∃ j, ∀ i ∈ I, f i = x →
      j ∈ I ∧ f j = f i ∧ p j ≤ p i := by
    by_cases q : x ∈ I.image f
    · obtain ⟨j,l,w⟩ := exists_min_image _ p (cl_image q)
      obtain ⟨m,u⟩ := mem_cl.mp l
      exact ⟨j,fun i a b => ⟨m,u.trans b.symm,w i (mem_cl.mpr ⟨a,b⟩)⟩⟩
    exact ⟨t,fun i m s => (q (mem_image.mpr ⟨i,m,s⟩)).elim⟩
  choose r u using pick
  exact ⟨fun i => r (f i),fun _ _ _ _ e => congrArg r e,fun i m => u _ _ m rfl⟩

theorem last (I : Finset ι) (f : ι → β) (p : ι → τ) :
    ∃ r : ι → ι, Knows I f r ∧
      ∀ i ∈ I, r i ∈ I ∧ f (r i) = f i ∧ p i ≤ p (r i) :=
  first I f (OrderDual.toDual ∘ p)

/-- The selected direction, with the physical edge ordered by role. -/
def flip (u : Bool) (x : α × α) := if u then x.swap else x

theorem flip_cases (u : Bool) (x : α × α) : flip u x = x ∨ flip u x = x.swap := by
  cases u <;> simp [flip]

omit [LinearOrder τ] in
theorem same_pair {x : α × α} {y : τ × α × α} (z : Matches y x.1 x.2) :
    ∃ u, flip u x = y.2 := by
  rcases z with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨false,Prod.ext a.symm b.symm⟩
  exact ⟨true,Prod.ext a.symm b.symm⟩

/-- A direction selected on a block of marks. A singleton time
is stored as a record. In this case no direction is required. -/
structure Ends (I : Finset ι) (p : ι → τ) (e : ι → α × α) (k : ι → κ)
    (n D : ℕ) where
  out : τ → α → Finset α
  dir : ι → Bool
  start : ι → ι
  stop : ι → ι
  size : (I.image start).card ≤ n
  degree : ∀ t x, (out t x).card ≤ D
  first : ∀ ⦃i⦄, i ∈ I → start i ∈ I ∧ p (start i) ≤ p i
  last : ∀ ⦃i⦄, i ∈ I → stop i ∈ I ∧ p i ≤ p (stop i)
  left : ∀ ⦃i⦄, i ∈ I → start (start i) = start i
  right : ∀ ⦃i⦄, i ∈ I → start (stop i) = start i
  label : Knows I start e
  name : Knows I start k
  finish : Knows I start stop
  side : Knows I start dir
  live : ∀ ⦃i⦄, i ∈ I → p (start i) < p (stop i) →
    ∀ t, p (start i) ≤ t → t ≤ p (stop i) →
      (flip (dir i) (e i)).2 ∈ out t (flip (dir i) (e i)).1

theorem Ends.stop_size (a : Ends I p e k n D) : (I.image a.stop).card ≤ n :=
  a.finish.card.trans a.size

/-- Abstract construction. The clock u gives a possibly unoccupied
starting time and f describes the interval. Each fiber is then trimmed
to two actual observations. -/
theorem trim [DecidableEq β] {u : ι → τ} {out : τ → α → Finset α} {dir : ι → Bool}
    (size : (I.image f).card ≤ n) (degree : ∀ t x, (out t x).card ≤ D)
    (edge : Knows I f e) (key : Knows I f k) (time : Knows I f u) (way : Knows I f dir)
    (begin₀ : ∀ i ∈ I, u i ≤ p i)
    (live : ∀ i ∈ I, u i < p i → ∀ t, u i ≤ t → t ≤ p i →
      (flip (dir i) (e i)).2 ∈ out t (flip (dir i) (e i)).1) :
    Nonempty (Ends I p e k n D) := by
  obtain ⟨a,prior,l⟩ := first I f p
  obtain ⟨b,after,r⟩ := last I f p
  have back : Knows I a f := fun i m j v eq =>
    (l i m).2.1.symm.trans ((congrArg f eq).trans (l j v).2.1)
  refine ⟨⟨out,dir,a,b,prior.card.trans size,degree,
    fun i m => ⟨(l i m).1,(l i m).2.2⟩,fun i m => ⟨(r i m).1,(r i m).2.2⟩,
    fun i m => prior (l i m).1 m (l i m).2.1,fun i m => prior (r i m).1 m (r i m).2.1,
    back.trans edge,back.trans key,back.trans after,back.trans way,?_⟩⟩
  intro i m lt t y z
  obtain ⟨v,q,_⟩ := r i m
  have h : u (b i) ≤ p (a i) := (time v (l i m).1
    (q.trans (l i m).2.1.symm)).trans_le (begin₀ _ (l i m).1)
  have read := live _ v (h.trans_lt lt) t (h.trans y) z
  rwa [way v m q,edge v m q] at read

end
end Voronoi.Tickets
