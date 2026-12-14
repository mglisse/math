import Voronoi.Exponent.Hierarchy

/-!
# Stopping inside a single stage

Given the occurrences of a pair, a rule marks certain transitions
as interior. All singleton arrivals can be charged. Stop at the
earlier of the b-th charge and a singleton. An early stop thus has
b actual interior transitions and all their witnesses are available.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {ι α : Type*} {B L R b h t : ℕ} {p : Hierarchy ι α B L} {A : Finset ι}

noncomputable def occupied (p : Hierarchy ι α B L) (A : Finset ι) (V : Finset α) :=
  (A.image p.key).filter fun x => x ∈ V

theorem mem_occupied {V : Finset α} {x : α} :
    x ∈ occupied p A V ↔ (∃ i ∈ A, p.key i = x) ∧ x ∈ V := by
  simp [occupied]

structure Rule (p : Hierarchy ι α B L) (A : Finset ι) (R : ℕ) where
  interior : Finset α → Finset α → Prop
  ordinary : ∀ U ⊆ p.S, ((p.split U).filter fun V =>
    1 < V.card ∧ (occupied p A V).Nonempty ∧ ¬ interior U V).card ≤ R

namespace Rule

variable (f : Rule p A R) {i j : ι}

def paid (t : ℕ) (i : ι) :=
  (p.node (t+1) i).card = 1 ∨ f.interior (p.node t i) (p.node (t+1) i)

noncomputable def history (d : ℕ) (i : ι) :=
  (range d).filter fun t => f.paid t i

def due (b h : ℕ) (i : ι) (d : ℕ) : Prop :=
  (p.node d i).card = 1 ∨ b ≤ (f.history d i).card ∨ d = h

theorem bounded (b h : ℕ) (i : ι) : ∃ d, f.due b h i d := ⟨h,.inr (.inr rfl)⟩

noncomputable def stop (b h : ℕ) (i : ι) := Nat.find (f.bounded b h i)

theorem depth (b h : ℕ) (i : ι) : f.stop b h i ≤ h :=
  Nat.find_min' (f.bounded b h i) (.inr (.inr rfl))

theorem before (lt : t < f.stop b h i) :
    (p.node t i).card ≠ 1 ∧ (f.history t i).card < b := by
  have v := Nat.find_min (f.bounded b h i) lt
  exact ⟨fun a => v (.inl a),lt_of_not_ge (fun a => v (.inr (.inl a)))⟩

theorem budget (b h : ℕ) (i : ι) : (f.history (f.stop b h i) i).card ≤ b := by
  cases eq : f.stop b h i with
  | zero => simp [history]
  | succ t =>
    have prev := (f.before (show t < f.stop b h i by omega)).2
    have sub : f.history (t+1) i ⊆ insert t (f.history t i) := by
      intro u hu
      obtain ⟨m,e⟩ := mem_filter.mp hu
      rcases (Nat.le_of_lt_succ (mem_range.mp m)).eq_or_lt with a|a
      · exact mem_insert.mpr (.inl a)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr a,e⟩)
    exact (card_le_card sub).trans ((card_insert_le t _).trans prev)

theorem remaining (b h : ℕ) (i : ι) :
    Count.Step.remaining f.paid (f.stop b h) 0 i ≤ b := by
  have eq : Ico 0 (f.stop b h i) = range (f.stop b h i) := by ext; simp
  rw [Count.Step.remaining,eq]
  exact f.budget b h i

theorem early (depth : p.S.card ≤ L^h) (big : 1 < (p.node (f.stop b h i) i).card) :
    (f.history (f.stop b h i) i).card = b ∧
    ∀ t ∈ f.history (f.stop b h i) i, t < f.stop b h i ∧
      f.interior (p.node t i) (p.node (t+1) i) := by
  have due : f.due b h i (f.stop b h i) := Nat.find_spec (f.bounded b h i)
  refine ⟨(f.budget b h i).antisymm ?_,?_⟩
  · rcases due with d|e|d
    · omega
    · exact e
    · rw [d,p.end_size depth] at big
      omega
  · intro t ht
    obtain ⟨d,a⟩ := mem_filter.mp ht
    have lt := mem_range.mp d
    exact ⟨lt,a.resolve_left (p.large_before big lt).ne'⟩

theorem common {d : ℕ} (same : p.node d i = p.node d j) : f.history d i = f.history d j := by
  ext t
  simp only [history,mem_filter,mem_range]
  by_cases lt : t < d
  · rw [paid,paid,p.earlier lt same,p.earlier lt.le same]
  · simp [lt]

/-- The branching statement needs no assumption on when the pair
stops. This also covers stages followed by a different kind of tree. -/
theorem branches (stop : ι → ℕ) : Count.Branches p.traces A stop f.paid B R := by
  intro t U
  by_cases hu : U ⊆ p.S
  · refine ⟨_,p.split U,f.ordinary U hu,(p.div U hu).count,?_⟩
    intro i hi _ eq
    change p.node t i = U at eq
    subst U
    change p.node (t+1) i ∈ _ ∨ p.node (t+1) i ∈ _ ∧ _
    by_cases cost : f.paid t i
    · exact .inr ⟨p.step t i,cost⟩
    have ne := (p.inside (t+1) i).2
    have pos := card_pos.mpr (show (p.node (t+1) i).Nonempty from ⟨_,ne⟩)
    have ns : (p.node (t+1) i).card ≠ 1 := fun e => cost (.inl e)
    exact .inl (mem_filter.mpr ⟨p.step t i,by omega,
      ⟨_,mem_occupied.mpr ⟨⟨i,hi,rfl⟩,ne⟩⟩,fun e => cost (.inr e)⟩)
  · refine ⟨∅,∅,by simp,by simp,?_⟩
    intro i _ _ eq
    exact (hu (eq ▸ (p.inside t i).1)).elim

end Rule

end Voronoi.Exponent
