import Voronoi.Tickets.Keys

/-!
# Testing repeated observations without changing the original label set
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

/-- At most one name of an edge can occur on every step. -/
def Unique (I : Finset ι) (p : ι → τ) (e : ι → α × α) (k : ι → κ) (b : ℕ) :=
  ∀ r s : Fin b → ι, ∀ x a c,
    (∀ i, r i ∈ I ∧ e (r i) = x ∧ k (r i) = a) →
    (∀ i, s i ∈ I ∧ e (s i) = x ∧ k (s i) = c) →
    (∀ i j, i < j → max (p (r i)) (p (s i)) < min (p (r j)) (p (s j))) →
    a = c

def RunsOf (I : Finset ι) (p : ι → τ) (e : ι → α × α) (k : ι → κ) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃u⦄, u ∈ I →
    e i = e j → e u = e i → k i = k j → p i ≤ p u → p u ≤ p j → k u = k i

theorem RunsOf.unique (t : RunsOf I p e k) (q : 2 ≤ b) : Unique I p e k b := by
  intro r s x a c l h u
  let i : Fin b := ⟨0,by omega⟩
  let j : Fin b := ⟨1,by omega⟩
  have v := u i j (show i < j from Nat.zero_lt_succ _)
  obtain ⟨ri,ai,xi⟩ := l i
  obtain ⟨rj,aj,xj⟩ := l j
  obtain ⟨si,bi,yi⟩ := h i
  obtain ⟨sj,bj,yj⟩ := h j
  rcases le_total (p (r i)) (p (s i)) with d|d
  · have z := t ri rj si (ai.trans aj.symm) (bi.trans ai.symm) (xi.trans xj.symm) d
      ((le_max_right _ _).trans (v.le.trans (min_le_left _ _)))
    exact xi.symm.trans (z.symm.trans yi)
  have z := t si sj ri (bi.trans bj.symm) (ai.trans bi.symm) (yi.trans yj.symm) d
    ((le_max_left _ _).trans (v.le.trans (min_le_right _ _)))
  exact xi.symm.trans (z.trans yi)

theorem RunsOf.sub (t : RunsOf I p e k) (s : J ⊆ I) : RunsOf J p e k :=
  fun _ x _ y _ z => t (s x) (s y) (s z)

variable [Fintype α]

/-- The order on the marks need not be injective. For each physical edge we
only have to consider observations with the same key on every step. -/
def Recurs (I : Finset ι) (p : ι → τ) (e : ι → α × α) (k : ι → κ) (b D : ℕ) :=
  ∀ (E : Finset (α × α)) (r : Fin b → E → ι),
    (∀ j a, r j a ∈ I) → (∀ j (a : E), e (r j a) = a.val) →
    (∀ j j' a, k (r j a) = k (r j' a)) →
    (∀ j j', j < j' → ∀ a a', p (r j a) < p (r j' a')) → Cheap E D

theorem Recurs.sub (t : Recurs I p e k b D) (s : J ⊆ I) : Recurs J p e k b D :=
  fun E r w => t E r (fun j a => s (w j a))

def mark (e : ι → α × α) (k : ι → κ) (i : ι) : (α × κ) × (α × κ) :=
  (((e i).1,k i),((e i).2,k i))

def times (I : Finset ι) (p : ι → τ) (e : ι → α × α) (k : ι → κ)
    (a : (α × κ) × (α × κ)) := (cl I (mark e k) a).image p

omit [Fintype α] [LinearOrder τ] in
theorem mark_count (I : Finset ι) (e : ι → α × α) (k : ι → κ) :
    (I.image (mark e k)).card ≤ (I.image fun i => (e i,k i)).card := by
  refine Knows.card (I:=I) (f:=fun i => (e i,k i)) (g:=mark e k) ?_
  intro i _ j _ eq
  obtain ⟨v,q⟩ := Prod.mk.inj eq
  rw [mark,mark,v,q]

omit [Fintype α] in
theorem request (e : ι → α × α) (k : ι → κ) (p : ι → τ) (m : i ∈ I) :
    p i ∈ demands Prod.fst (I.image (mark e k)) (times I p e k) (e i) :=
  mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem (mark e k) m,rfl⟩,
    mem_image_of_mem p (self _ m)⟩

/-- Turn the test on physical edges into the weighted test on copies.
Even when several names occur in one block, only names present in
every block have to be distinguished. -/
theorem copy_test (one : Unique I p e k b) (test : Recurs I p e k b D) :
    Test Prod.fst (I.image (mark e k)) (times I p e k) b D := by
  intro F sub used
  obtain ⟨t,z,gap⟩ := used
  have pick (j) (a : F) : ∃ i ∈ I, mark e k i = a.val ∧ p i = t j a := by
    obtain ⟨i,u,v⟩ := mem_image.mp (z j a)
    exact ⟨i,(mem_cl.mp u).1,(mem_cl.mp u).2,v⟩
  choose r l h o using pick
  let f := edge (Prod.fst : α × κ → α)
  have fst (j) (a : F) : e (r j a) = f a := congrArg f (h j a)
  have key (j) (a : F) : k (r j a) = a.val.1.2 := congrArg (·.1.2) (h j a)
  have ordered (i j) (q : i < j) (a c : F) : p (r i a) < p (r j c) := by
    rw [o,o]
    exact gap i j q a c
  have uniq : Set.InjOn f ↑F := by
    intro x u y v eq
    let a : F := ⟨x,u⟩
    let c : F := ⟨y,v⟩
    have same : x.1.2 = y.1.2 := one (fun j => r j a) (fun j => r j c) (f x) _ _
      (fun j => ⟨l j a,fst j a,key j a⟩)
      (fun j => ⟨l j c,(fst j c).trans eq.symm,key j c⟩)
      (fun i j q => max_lt (lt_min (ordered i j q a a) (ordered i j q a c))
        (lt_min (ordered i j q c a) (ordered i j q c c)))
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub u)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub v)
    change e i = e j at eq
    change k i = k j at same
    rw [mark,mark,eq,same]
  have lift (x : F.image f) : ∃ a : F, f a = x.val := by
    obtain ⟨a,u,v⟩ := mem_image.mp x.property
    exact ⟨⟨a,u⟩,v⟩
  choose a pick using lift
  have cost := test (F.image f) (fun j x => r j (a x))
    (fun j x => l j (a x)) (fun j x => (fst j (a x)).trans (pick x))
    (fun i j x => (key i _).trans (key j _).symm)
    (fun i j q x y => ordered i j q _ _)
  intro w
  specialize cost w
  rw [sum_image uniq] at cost
  exact cost

end
end Voronoi.Tickets
