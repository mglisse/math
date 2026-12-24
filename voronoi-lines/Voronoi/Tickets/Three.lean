import Voronoi.Tickets.Recover

/-!
# Keeping the three pair counts separate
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

/-- The order on the short pair is fixed before any graph test. -/
structure Trio (ι α : Type) where
  x : ι → α
  y : ι → α
  z : ι → α

def Trio.atEnd (a : Trio ι α) (c : Bool) (i : ι) := if c then a.y i else a.x i

def Trio.short (a : Trio ι α) (i : ι) := (a.x i,a.y i)

def Trio.long (a : Trio ι α) (c : Bool) (i : ι) := (a.atEnd c i,a.z i)

def Trio.pair (a : Trio ι α) (r : Option Bool) : ι → α × α :=
  r.elim a.short a.long

def Trio.labels (a : Trio ι α) (i : ι) : Finset α := {a.x i,a.y i,a.z i}

def Trio.Valid (a : Trio ι α) (I : Finset ι) :=
  Set.InjOn a.labels ↑I ∧ ∀ i ∈ I, (a.labels i).card = 3

def units (I : Finset ι) (e : ι → α × α) (p : ι → τ) :=
  (I.image fun i => (e i,p i)).card

def Trio.cost (a : Trio ι α) (I : Finset ι) (p : ι → τ) :=
  units I a.short p + units I (a.long false) p + units I (a.long true) p

def Trio.width (a : Trio ι α) (I : Finset ι) :=
  (I.image a.short).card + (I.image (a.long false)).card + (I.image (a.long true)).card

/-- A bound for subfamilies at a single time, measured in physical pairs. -/
def Trio.Local (a : Trio ι α) (I : Finset ι) (p : ι → τ) (L : ℕ) :=
  ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, p i = p j) → J.card ≤ a.width J * L

variable {a : Trio ι α} {c : Bool}

theorem Trio.Valid.sub (v : a.Valid I) (s : J ⊆ I) : a.Valid J :=
  ⟨v.1.mono s,fun i m => v.2 i (s m)⟩

theorem Trio.Local.sub (v : a.Local I p L) (s : J ⊆ I) : a.Local J p L :=
  fun _ m => v _ (m.trans s)

theorem Trio.Valid.distinct (v : a.Valid I) (m : i ∈ I) :
    a.x i ≠ a.y i ∧ a.x i ≠ a.z i ∧ a.y i ≠ a.z i := by
  have b := v.2 i m
  unfold labels at b
  by_contra! h
  have d : ({a.y i,a.z i} : Finset α).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have f : ({a.x i,a.z i} : Finset α).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  by_cases q : a.x i = a.y i
  · rw [q,insert_idem] at b
    omega
  by_cases l : a.x i = a.z i
  · rw [l,insert_comm,insert_eq_of_mem (mem_singleton_self _)] at b
    omega
  rw [h q l,insert_eq_of_mem (mem_singleton_self _)] at b
  omega

@[simp] theorem Trio.mem_labels {x : α} : x ∈ a.labels i ↔ x = a.x i ∨ x = a.y i ∨ x = a.z i := by
  simp [labels]

theorem Trio.Valid.pair (v : a.Valid I) (m : i ∈ I) (r : Option Bool) :
    (a.pair r i).1 ∈ a.labels i ∧ (a.pair r i).2 ∈ a.labels i ∧ (a.pair r i).1 ≠ (a.pair r i).2 := by
  obtain ⟨x,y,z⟩ := v.distinct m
  rcases r with _|(_|_) <;> simp [Trio.pair,short,long,atEnd,x,y,z]

theorem Trio.pairs (a : Trio ι α) (i : ι) {x y : α}
    (m : x ∈ a.labels i) (n : y ∈ a.labels i) (u : x ≠ y) :
    ∃ r, a.pair r i = (x,y) ∨ a.pair r i = (y,x) := by
  rcases mem_labels.mp m with rfl|rfl|rfl <;> rcases mem_labels.mp n with rfl|rfl|rfl
  · contradiction
  · exact ⟨none,.inl rfl⟩
  · exact ⟨some false,.inl rfl⟩
  · exact ⟨none,.inr rfl⟩
  · contradiction
  · exact ⟨some true,.inl rfl⟩
  · exact ⟨some false,.inr rfl⟩
  · exact ⟨some true,.inr rfl⟩
  · contradiction

theorem units_sub (s : J ⊆ I) (e : ι → α × α) (p : ι → τ) :
    units J e p ≤ units I e p := card_le_card (image_mono _ s)

theorem Trio.cost_sub (s : J ⊆ I) (a : Trio ι α) (p : ι → τ) :
    a.cost J p ≤ a.cost I p :=
  Nat.add_le_add (Nat.add_le_add (units_sub s _ _) (units_sub s _ _)) (units_sub s _ _)

theorem Trio.width_sub (s : J ⊆ I) (a : Trio ι α) :
    a.width J ≤ a.width I :=
  Nat.add_le_add (Nat.add_le_add (card_le_card (image_mono _ s))
    (card_le_card (image_mono _ s))) (card_le_card (image_mono _ s))

theorem units_sum (I : Finset ι) (e : ι → α × α) (p : ι → τ) :
    ∑ t ∈ I.image p, ((cl I p t).image e).card = units I e p := by
  rw [sum_classes]
  unfold units
  exact le_antisymm (Knows.card (fun _ _ _ _ h => congrArg Prod.swap h))
    (Knows.card (fun _ _ _ _ h => congrArg Prod.swap h))

theorem Trio.sum (a : Trio ι α) (I : Finset ι) (p : ι → τ) :
    ∑ t ∈ I.image p, a.width (cl I p t) = a.cost I p := by
  unfold width cost
  rw [sum_add_distrib,sum_add_distrib,units_sum,units_sum,units_sum]

theorem Trio.Local.count (loc : a.Local I p L) : I.card ≤ a.cost I p * L := by
  rw [← Trio.sum, sum_mul,card_eq_sum_card_fiberwise (s:=I) (f:=p) (t:=I.image p)
    (fun _ m => mem_image_of_mem _ m)]
  exact sum_le_sum fun t _ => loc (cl I p t) (filter_subset _ _) fun _ m _ n =>
    (mem_cl.mp m).2.trans (mem_cl.mp n).2.symm

end
end Voronoi.Tickets
