import Voronoi.Repetition.Pass

/-!
# Counting depths by bisecting the depth axis
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {H : Finset ℕ}

def Both (H : Finset ℕ) (k r : ℕ) :=
  2*r ∈ byBlock H (2^k) ∧ 2*r+1 ∈ byBlock H (2^k)

def goodRows (H : Finset ℕ) (b k : ℕ) :=
  (byBlock H (span k)).filter (fun r => Both H k r ∧ b ≤ (bands (byBlock H (span k)) r).card)

theorem row_pair (p : Both H k r) :
    ∃ i ∈ H, ∃ j ∈ H, row k i = r ∧ row k j = r ∧ i < j := by
  obtain ⟨i,m,u⟩ := mem_image.mp p.1
  obtain ⟨j,n,v⟩ := mem_image.mp p.2
  refine ⟨i,m,j,n,?_,?_,?_⟩
  · rw [row_alt,u]; omega
  · rw [row_alt,v]; omega
  · exact lt_of_not_ge fun q => (show i/2^k < j/2^k by omega).not_ge (Nat.div_le_div_right q)

theorem row_image (H : Finset ℕ) (k : ℕ) :
    (byBlock H (2^k)).image (· / 2) = byBlock H (span k) := by
  simp only [byBlock,image_image,Function.comp_def,Nat.div_div_eq_div_mul,span,pow_succ]

theorem row_fiber (H : Finset ℕ) (k r : ℕ) :
    ((byBlock H (2^k)).filter (· / 2 = r)).card ≤ 1 + (if Both H k r then 1 else 0) := by
  let G := (byBlock H (2^k)).filter (· / 2 = r)
  have g : G ⊆ {2*r,2*r+1} := by
    intro i m
    have d := (mem_filter.mp m).2
    rw [mem_insert,mem_singleton]
    omega
  split
  · exact (card_le_card g).trans (by simp)
  · next l =>
    rw [add_zero]
    by_contra! p
    obtain ⟨i,w,j,x,z⟩ := Finset.one_lt_card.mp p
    have si := g w
    have sj := g x
    simp only [mem_insert,mem_singleton] at si sj
    obtain ⟨u,_⟩ := mem_filter.mp w
    obtain ⟨v,_⟩ := mem_filter.mp x
    exact l (by unfold Both; rcases si with rfl | rfl <;> rcases sj with g | g <;> simp_all)

theorem levels_step (z : ∀ t ∈ H, t ≤ h) (b k : ℕ) :
    (byBlock H (2^k)).card ≤ (byBlock H (2^(k+1))).card +
      ((bits h + 1)^b + (goodRows H b k).card) := by
  let G := byBlock H (span k)
  have size : ∀ t ∈ G, t ≤ h := by
    intro t m
    obtain ⟨u,mu,rfl⟩ := mem_image.mp m
    exact (Nat.div_le_self _ _).trans (z u mu)
  have a : Set.MapsTo (· / 2) (↑(byBlock H (2^k)) : Set ℕ) (↑G : Set ℕ) := by
    intro i m
    change i/2 ∈ byBlock H (span k)
    rw [← row_image]
    exact mem_image_of_mem _ m
  have c : G.filter (Both H k) ⊆ stale b G ∪ goodRows H b k := by
    intro r m
    obtain ⟨u,v⟩ := mem_filter.mp m
    rcases lt_or_ge (bands G r).card b with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨u,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨u,v,e⟩)
  have e := sum_le_sum (s:=G) (fun r _ => row_fiber H k r)
  rw [← card_eq_sum_card_fiberwise a,sum_add_distrib,← sum_filter] at e
  simp only [sum_const,smul_eq_mul,mul_one] at e
  exact e.trans (Nat.add_le_add_left ((card_le_card c).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (stale_size b size) _))) _)

theorem levels_count (z : ∀ t ∈ H, t ≤ h) (b : ℕ) :
    H.card ≤ 1 + bits h*(bits h + 1)^b +
      ∑ k ∈ range (bits h), (goodRows H b k).card := by
  have c : ∀ n : ℕ, H.card ≤ (byBlock H (2^n)).card + n*(bits h + 1)^b +
      ∑ k ∈ range n, (goodRows H b k).card := by
    intro n
    induction n with
    | zero => simp [byBlock]
    | succ n ih =>
      have p := levels_step z b n
      rw [sum_range_succ,add_mul,one_mul]
      omega
  have r : byBlock H (2^bits h) ⊆ {0} := by
    intro t m
    obtain ⟨u,mu,rfl⟩ := mem_image.mp m
    exact mem_singleton.mpr (Nat.div_eq_of_lt ((z _ mu).trans_lt (bits_large _)))
  exact (c _).trans (Nat.add_le_add_right (Nat.add_le_add_right
    ((card_le_card r).trans_eq (card_singleton _)) _) _)

end
end Voronoi.Repetition
