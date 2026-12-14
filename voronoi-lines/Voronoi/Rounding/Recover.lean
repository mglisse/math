import Voronoi.Rounding.Ranks
import Voronoi.Exponent.Storage

/-!
# Recovering a simultaneous clique from one of the rounded intervals
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

namespace Flow

open Voronoi.Exponent

section Slots

variable {φ : α → ι → ι} (f : Flow B C D φ) {x y : α} {s t : ι}

def copies :=
  (univ : Finset (α × α)).biUnion fun e =>
    (f.slots e.1 e.2).image (fun i => (i,e))

theorem copies_size : f.copies.card ≤ 4 * C := by
  have b : (f.copies.card : ℝ) ≤ 4 * C := by
    calc
      _ ≤ ∑ e : α × α, ((f.slots e.1 e.2).card : ℝ) := by
        exact_mod_cast (show f.copies.card ≤ ∑ e : α × α, (f.slots e.1 e.2).card from
          card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
      _ ≤ ∑ e : α × α, 4 * f.amount e.1 e.2 := sum_le_sum fun _ _ => f.slots_size _ _
      _ ≤ _ := by
        rw [← mul_sum,Fintype.sum_prod_type]
        exact mul_le_mul_of_nonneg_left f.budget (by norm_num)
  exact_mod_cast b

end Slots

variable (f : Flow B C D) {x y : α} {s t : ι}

def atMark (S : Finset α) (t : ι) :=
  f.copies.filter fun e => e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2 ∧
    1 ≤ 2 * f.live e.2.1 e.2.2 t ∧ e.1 = f.first e.2.1 e.2.2 t

theorem member {S : Finset α} (a : x ∈ S) (b : y ∈ S) (ne : x ≠ y)
    (g : 1 ≤ 2 * f.live x y t) :
    (f.first x y t,x,y) ∈ f.atMark S t := by
  refine mem_filter.mpr ⟨?_,a,b,ne,g,rfl⟩
  have slot : f.first x y t ∈ f.slots x y :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,g⟩)
  exact mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_image_of_mem (fun i => (i,(x,y))) slot⟩

theorem available (S : Finset α) (t : ι) :
    Storage.Available id f.out (f.atMark S t) S := by
  constructor
  · intro e he
    obtain ⟨x,y,n,_⟩ := (mem_filter.mp he).2
    exact ⟨x,y,n⟩
  · intro e he g hg l
    obtain ⟨_,_,_,a,b⟩ := (mem_filter.mp he).2
    have r := (mem_filter.mp hg).2.2.2.2.2
    exact mem_filter.mpr ⟨mem_univ _,f.warm a (b.symm.trans_le l)
      (r.trans_le (f.first_le _ _ _))⟩

def Complete (B : α × α → Finset ι) (S : Finset α) (t : ι) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ∈ B (x,y) ∨ t ∈ B (y,x)

theorem cover {S : Finset α} (m : Complete B S t) :
    Storage.Covers (f.atMark S t) S := by
  intro x hx y hy ne
  have g : 1 ≤ f.live x y t + f.live y x t := by
    rcases m x hx y hy ne with a|a
    · exact f.enough _ _ _ a
    · rw [add_comm]; exact f.enough _ _ _ a
  by_cases a : 1 ≤ 2 * f.live x y t
  · exact ⟨_,f.member hx hy ne a,.inl ⟨rfl,rfl⟩⟩
  · have b : 1 ≤ 2 * f.live y x t := by linarith
    exact ⟨_,f.member hy hx ne.symm b,.inr ⟨rfl,rfl⟩⟩

include f in
theorem count (M : Finset (Finset α))
    (h : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Complete B S t) :
    M.card ≤ 4*C*((k+2)*(4*D))^k := by
  let sets (e : ι × α × α) := Storage.generate (f.out e.1) {e.2.1,e.2.2} k
  have sub : M ⊆ f.copies.biUnion sets := by
    intro S hs
    obtain ⟨size,t,q⟩ := h S hs
    obtain ⟨e,he,g⟩ := Storage.recover_available id f.out k _ S size
      (f.available S t) (f.cover q)
    exact mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,g⟩
  refine (card_le_card sub).trans ((Storage.union_card_le _ _ ?_).trans
    (Nat.mul_le_mul_right _ f.copies_size))
  intro e _
  refine Storage.generate_card _ _ (f.out_size e.1) k ?_
  have a := card_insert_le e.2.1 ({e.2.2} : Finset α)
  rw [card_singleton] at a
  omega

end Flow

/-- A bound n + K W on separated subfamilies with W price events
charges all the cliques to O(n) copies with at most O(K+1) choices
per label to be recovered. -/
theorem cliques (M : Finset (Finset α)) (h : Budget B n K) (l : Small B)
    (pn : 0 < n) (m : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete B S t) :
    M.card ≤ 16*n*((k+2)*(4*scale K))^k := by
  obtain ⟨f⟩ := flow h l pn
  exact (f.count M m).trans_eq (by ring)

end
end Voronoi.Rounding
