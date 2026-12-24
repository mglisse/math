import Voronoi.Columns.Rows

/-!
# Marking between observed parameters in a linear order
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

variable {β : Type} [LinearOrder β] {T : Finset β} {f g : β → α} {z : ℕ → β}

structure Column (s : ℕ) (T : Finset β) (S : Finset α) (f : β → α) : Prop where
  mem : ∀ i ∈ T, f i ∈ S
  cuts : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ∃ D : Finset β, D.card ≤ s ∧
    ∀ i ∈ T, f i = a → ∀ j ∈ T, f j = c →
      ∃ z ∈ D, min i j ≤ z ∧ z ≤ max i j

structure Listing (T : Finset β) (z : ℕ → β) : Prop where
  mem : ∀ i < T.card, z i ∈ T
  strict : ∀ i < T.card, ∀ j < i, z j < z i

theorem listing (e : T.Nonempty) : ∃ z, Listing T z := by
  obtain ⟨x,_⟩ := e
  let f (i : ℕ) := if h : i < T.card then T.orderEmbOfFin rfl ⟨i,h⟩ else x
  refine ⟨f,fun i hi => ?_,fun i hi j hj => ?_⟩
  · simp only [f,dif_pos hi]
    exact orderEmbOfFin_mem ..
  · simp only [f,dif_pos hi,dif_pos (hj.trans hi)]
    exact (T.orderEmbOfFin rfl).strictMono (show (⟨j,hj.trans hi⟩ : Fin T.card) < ⟨i,hi⟩ from hj)

def slot (z : ℕ → β) (n : ℕ) (t : β) :=
  let D := (range n).filter fun i => t ≤ z i
  if e : D.Nonempty then D.min' e else 0

theorem Listing.between (l : Listing T z) (hi : i < T.card) (hj : j < T.card)
    (t : β) (u : z i ≤ t) (v : t ≤ z j) :
    i ≤ slot z T.card t ∧ slot z T.card t ≤ j := by
  let D := (range T.card).filter fun i => t ≤ z i
  have m : j ∈ D := mem_filter.mpr ⟨mem_range.mpr hj,v⟩
  have e : D.Nonempty := ⟨j,m⟩
  simp only [slot,show (range T.card).filter (fun i => t ≤ z i) = D from rfl,dif_pos e]
  refine ⟨?_,min'_le _ _ m⟩
  by_contra! h
  exact (l.strict _ hi _ h).not_ge (u.trans (mem_filter.mp (D.min'_mem e)).2)

theorem Column.word (w : Column s T S f) (l : Listing T z) :
    Word s T.card S (f ∘ z) := by
  refine ⟨fun i hi => w.mem _ (l.mem i hi),?_⟩
  intro a u c v ne
  obtain ⟨D,r,h⟩ := w.cuts a u c v ne
  refine ⟨D.image (slot z T.card),card_image_le.trans r,?_⟩
  intro i hi mi j hj mj
  obtain ⟨t,m,x,y⟩ := h _ (l.mem _ hi) mi _ (l.mem _ hj) mj
  refine ⟨_,mem_image_of_mem _ m,?_⟩
  rcases le_total (z i) (z j) with o|o
  · rw [min_eq_left o] at x
    rw [max_eq_right o] at y
    obtain ⟨p,q⟩ := l.between hi hj t x y
    exact ⟨(min_le_left _ _).trans p,q.trans (le_max_right _ _)⟩
  · rw [min_eq_right o] at x
    rw [max_eq_left o] at y
    obtain ⟨p,q⟩ := l.between hj hi t x y
    exact ⟨(min_le_right _ _).trans p,q.trans (le_max_left _ _)⟩

theorem Listing.few (l : Listing T z)
    (p : ∀ a ∈ S, ∀ c ∈ S, ∃ D : Finset β, D.card ≤ B ∧
      ∀ i ∈ T, f i = a → g i = c → i ∈ D)
    (u : Column s T S f) (v : Column s T S g) :
    Few T.card B (f ∘ z) (g ∘ z) := by
  intro a c
  let E := (range T.card).filter fun i => f (z i) = a ∧ g (z i) = c
  change E.card ≤ _
  rcases E.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  obtain ⟨m,rfl,rfl⟩ := mem_filter.mp hi
  have e := l.mem _ (mem_range.mp m)
  obtain ⟨D,w,t⟩ := p _ (u.mem _ e) _ (v.mem _ e)
  refine (card_le_card_of_injOn z ?_ ?_).trans w
  · intro j hj
    obtain ⟨y,a,c⟩ := mem_filter.mp (show j ∈ E from hj)
    exact t _ (l.mem _ (mem_range.mp y)) a c
  · intro j hj k hk eq
    rcases lt_trichotomy j k with o|o|o
    · exact (l.strict k (mem_range.mp (mem_filter.mp (show k ∈ E from hk)).1) j o).ne eq |>.elim
    · exact o
    · exact (l.strict j (mem_range.mp (mem_filter.mp (show j ∈ E from hj)).1) k o).ne eq.symm |>.elim

end
end Voronoi.Columns
