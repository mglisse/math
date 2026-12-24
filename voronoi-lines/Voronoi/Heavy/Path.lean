import Voronoi.Heavy.Forest
import Voronoi.Short.Slow

/-!
# Applying the ordered repetition estimate to one path
-/

namespace Voronoi.Heavy

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E G : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ}

/-- Every graph appearing in b disjoint ordered parts of a single branch
has bounded density on every subset of its labels. -/
def Test (E : γ → Finset (α × α)) (b D : ℕ) :=
  ∀ (F : Finset (α × α)) (r : Fin b → F → γ),
    (∀ i e, e.val ∈ E (r i e)) → (∀ i e f, r i e ≤ r i f ∨ r i f ≤ r i e) →
    (∀ i j, i < j → ∀ e f, r i e < r j f) → Cheap F D

def Ends (E : γ → Finset (α × α)) (V : γ → Finset α) :=
  ∀ v, ∀ e ∈ E v, e.1 ∈ V v ∧ e.2 ∈ V v

omit [Fintype γ] in
theorem Test.sub (a : Test E b D) (sub : ∀ v, G v ⊆ E v) : Test G b D :=
  fun F r g => a F r (fun i e => sub _ (g i e))

omit [Fintype α] [Fintype γ] [PartialOrder γ] in
theorem Ends.sub (p : Ends E V) (sub : ∀ v, G v ⊆ E v) : Ends G V :=
  fun v e h => p v e (sub v h)

def stamp (v : γ) : ℕᵒᵈ := OrderDual.toDual (below v).card

theorem stamp_strict : StrictMono (stamp (γ:=γ)) :=
  fun _ _ g => below_lt g

theorem Forest.reflect (τ : Forest γ) (a : v ∈ τ.path s) (c : w ∈ τ.path s)
    (u : stamp v < stamp w) : v < w :=
  lt_of_le_not_ge ((τ.chain a c).resolve_right (fun g => u.not_ge (stamp_strict.monotone g)))
    (fun g => u.not_ge (stamp_strict.monotone g))

theorem Forest.stamp_inj (τ : Forest γ) (s : γ) :
    Set.InjOn stamp (↑(τ.path s) : Set γ) := by
  intro v a w c same
  rcases τ.chain a c with h|h
  · exact h.eq_or_lt.resolve_right fun l => (stamp_strict l).ne same
  exact (h.eq_or_lt.resolve_right fun l => (stamp_strict l).ne same.symm).symm

def times {β : Type} (A : Finset γ) (B : γ → Finset β) (x : β) :=
  (A.filter fun v => x ∈ B v).image stamp

theorem mem_times {β : Type} {B : γ → Finset β} {x : β} {i : ℕᵒᵈ} :
    i ∈ times A B x ↔ ∃ v ∈ A, x ∈ B v ∧ stamp v = i := by
  simp [times,and_assoc]

theorem sum_times {β : Type} (B : γ → Finset β) (W : Finset β)
    (cover : ∀ v ∈ A, B v ⊆ W) (inj : Set.InjOn stamp (↑A : Set γ)) :
    ∑ x ∈ W, (times A B x).card = ∑ v ∈ A, (B v).card := by
  have count (x) : (times A B x).card = ∑ v ∈ A, if x ∈ B v then 1 else 0 := by
    unfold times
    rw [card_image_of_injOn (inj.mono (show ↑(A.filter (fun v => x ∈ B v)) ⊆ (↑A : Set γ)
      from fun _ m => (mem_filter.mp m).1)),card_filter]
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun v m => ?_
  rw [← card_filter]
  congr 1
  ext x
  exact mem_filter.trans ⟨fun g => g.2, fun g => ⟨cover v m g,g⟩⟩

theorem Forest.ordered (τ : Forest γ) (s : γ) (k : Test E b D) :
    Limit ((τ.path s).biUnion E) (times (τ.path s) E) b D := by
  rintro F _ ⟨x,m,l⟩
  choose r a using fun i e => mem_times.mp (m i e)
  apply k F r (fun i e => (a i e).2.1) (fun i e f => τ.chain (a i e).1 (a i f).1)
  intro i j ij e f
  apply τ.reflect (a i e).1 (a j f).1
  rw [(a i e).2.2,(a j f).2.2]
  exact l i j ij e f

omit [Fintype α] in
theorem charged (p : Ends E V) (A : Finset γ) :
    Charged (A.biUnion E) (times A E) (times A V) := by
  intro e _
  have sub (x : α) (inc : x = e.1 ∨ x = e.2) : Separated (times A E e) (times A V x) := by
    intro i m j _ l
    obtain ⟨v,a,g,rfl⟩ := mem_times.mp m
    refine ⟨_,mem_times.mpr ⟨v,a,?_,rfl⟩,le_rfl,l.le⟩
    rcases inc with rfl|rfl
    · exact (p _ _ g).1
    exact (p _ _ g).2
  exact ⟨sub _ (.inl rfl),sub _ (.inr rfl)⟩

theorem Forest.path_bound (τ : Forest γ) (s : γ) (size : Fintype.card γ ≤ 2^h)
    (k : Test E b D) (p : Ends E V) :
    ∑ v ∈ τ.path s, (E v).card ≤ Short.price b h * ((τ.path s).biUnion E).card +
      Short.price b h * D * ∑ v ∈ τ.path s, (V v).card := by
  let A := τ.path s
  have inside {β : Type} (B : γ → Finset β) (x : β) : times A B x ⊆ A.image stamp :=
    image_mono _ (filter_subset _ _)
  have bound := Short.valid b h (card_image_le.trans ((card_le_univ A).trans size))
    (fun e _ => inside E e) (inside V) (τ.ordered s k) (charged p A)
  unfold mass weight at bound
  rw [sum_times E _ (fun v m _ g => mem_biUnion.mpr ⟨v,m,g⟩) (τ.stamp_inj s),
    sum_times V _ (fun _ _ => subset_univ _) (τ.stamp_inj s)] at bound
  exact bound

end
end Voronoi.Heavy
