import Voronoi.Endpoint.Span
import Voronoi.Repetition.Growth

/-!
# Selecting a separated set of appearances with a bounded loss
-/

namespace Voronoi.Endpoint

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ν : Type} {h b k n C D i j t r : ℕ}
variable {S T U V : Finset ν} {P Q : Finset ℕ}
variable {events : α → Finset ℕ} {f : ν → α × α} {d : ν → ℕ} {w : ν → β}
variable {e : α × α} {u v : ν}

def gap (P : Finset ℕ) (i j : ℕ) :=
  i = j ∨ ∀ t ∈ P, min i j ≤ t → t ≤ max i j → False

theorem gap.symm (p : gap P i j) : gap P j i := by
  rcases p with rfl|a
  · exact .inl rfl
  · rw [gap,min_comm,max_comm]
    exact .inr a

theorem gap.refl (P : Finset ℕ) (i : ℕ) : gap P i i := .inl rfl

theorem gap.trans (a : gap P i t) (b : gap P t j) : gap P i j := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  right
  intro k m x y
  by_cases z : min i t ≤ k ∧ k ≤ max i t
  · exact a k m z.1 z.2
  · exact b k m (by omega) (by omega)

theorem gap.sub (a : gap P i j) (b : Q ⊆ P) : gap Q i j :=
  a.imp id (fun e _ h => e _ (b h))

def freeOn (T : Finset ν) (d : ν → ℕ) (P : Finset ℕ) :=
  ∀ u ∈ T, ∀ v ∈ T, gap P (d u) (d v)

variable [DecidableEq β]

def fewInGap (S : Finset ν) (f : ν → α × α) (d : ν → ℕ)
    (events : α → Finset ℕ) (w : ν → β) (n : ℕ) :=
  ∀ T ⊆ S, ∀ e, (∀ u ∈ T, f u = e) → ∀ a : Bool, freeOn T d (events (side a e)) →
    (T.image w).card ≤ n

def selected (S : Finset ν) (f : ν → α × α) (d : ν → ℕ)
    (events : α → Finset ℕ) :=
  ∀ u ∈ S, ∀ v ∈ S, f u = f v → ∀ a : Bool,
    gap (events (side a (f u))) (d u) (d v) → u = v

theorem thin (g : fewInGap S f d events w n) :
    ∃ V ⊆ S, selected V f d events ∧ (S.image w).card ≤ V.card*(n+n) := by
  let M := S.powerset.filter fun T => selected T f d events
  obtain ⟨V,h,b⟩ := exists_max_image M card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [selected]⟩⟩
  obtain ⟨a,p⟩ := mem_filter.mp h
  let box (u : ν) (j : Bool) := S.filter fun v =>
    f v = f u ∧ gap (events (side j (f u))) (d u) (d v)
  have q (u) (j) : ((box u j).image w).card ≤ n := by
    refine g _ (filter_subset _ _) (f u) (fun _ m => (mem_filter.mp m).2.1) j ?_
    exact fun _ l _ r => (mem_filter.mp l).2.2.symm.trans (mem_filter.mp r).2.2
  have sub : S.image w ⊆ V.biUnion fun u =>
      (box u false).image w ∪ (box u true).image w := by
    intro x m
    obtain ⟨z,mz,rfl⟩ := mem_image.mp m
    by_contra e
    have no (u) (mu : u ∈ V) (eq : f z = f u) (j : Bool)
        (l : gap (events (side j (f u))) (d u) (d z)) : False := by
      have m1 := mem_image_of_mem w (show z ∈ box u j from mem_filter.mpr ⟨mz,eq,l⟩)
      apply e
      refine mem_biUnion.mpr ⟨u,mu,?_⟩
      cases j
      · exact mem_union_left _ m1
      · exact mem_union_right _ m1
    have add : selected (insert z V) f d events := by
      intro u mu v mv eq j l
      rcases mem_insert.mp mu with rfl|a1 <;> rcases mem_insert.mp mv with rfl|b1
      · rfl
      · rw [eq] at l
        exact (no _ b1 eq j l.symm).elim
      · exact (no _ a1 eq.symm j l).elim
      · exact p _ a1 _ b1 eq j l
    have inc := insert_subset mz (mem_powerset.mp a)
    have c := b _ (mem_filter.mpr ⟨mem_powerset.mpr inc,add⟩)
    have n : z ∉ V := fun y => no _ y rfl false (.refl _ _)
    rw [card_insert_of_notMem n] at c
    omega
  exact ⟨V,mem_powerset.mp a,p,(card_le_card sub).trans
    (Exponent.Storage.union_card_le _ _ fun u _ =>
      (card_union_le ..).trans (Nat.add_le_add (q u false) (q u true)))⟩

end
end Voronoi.Endpoint
