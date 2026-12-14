import Voronoi.Exponent.TestGraph

/-!
# Disjoint enlarged spans between two reserved blocks

A single middle block supplies one span. Extend its upper end by
a constant factor to fit the desired interval. The expansion and the
margins at both reserved blocks can be chosen before the series.
-/

namespace Voronoi.Exponent.Nearest.Series

open Finset Set
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {f : Finset S.label → ℝ} {M R K : ℝ} {b n : ℕ}

def middle (j : Fin n) : Fin (n+2) := ⟨j.val+1,by omega⟩

def select (A : Series S f b K) (j : Fin n ↪o Fin b) : Series S f n K where
  part t := A.part (j t)
  sub _ := A.sub _
  full _ := A.full _
  gaps _ _ e := A.gaps (j.strictMono e)

structure Windows (A : Series S f (n+2) K) (M R : ℝ) (L U : Fin n → ℝ) : Prop where
  first : ∀ i, ∃ x ∈ A.part (middle i), L i = f x
  pos : ∀ i, 0 < L i
  long : ∀ i, M*L i ≤ U i
  within : ∀ i, ∀ x ∈ A.part (middle i), f x ∈ Icc (L i) (U i)
  past : ∀ i, ∀ x ∈ A.part 0, R*f x ≤ L i
  future : ∀ i, ∀ x ∈ A.part (Fin.last (n+1)), R*U i ≤ f x
  apart : ∀ ⦃i j⦄, i < j → U i < L j

theorem Windows.spans {A : Series S f (n+1+2) K} {L U : Fin (n+1) → ℝ}
    (w : Windows A M R L U) : Spans Finset.univ L U n :=
  Spans.of_ordered (by simp) fun _ _ _ _ e => w.apart e

theorem windows (A : Series S f (n+2) (M*R))
    (size : 1 ≤ M) (sep : 1 ≤ R) (pos : ∀ i ∈ S.M, 0 < f i) :
    ∃ L U, Windows A M R L U := by
  obtain ⟨l,u,p,le,gap,bd⟩ := A.bounds pos
  obtain ⟨a,ha,ha'⟩ := show ∃ a : Fin (n+2) → Finset S.label,
      (∀ j, a j ∈ A.part j) ∧ ∀ j, ∀ x ∈ A.part j, f (a j) ≤ f x by
    choose a ha step using fun j => exists_min_image (A.part j) f (A.full j)
    exact ⟨a,ha,step⟩
  let L := fun i : Fin n => f (a (middle i))
  let U := fun i : Fin n => M*u (middle i)
  have m := zero_lt_one.trans_le size
  have r := zero_lt_one.trans_le sep
  have up (j) := (p j).trans_le (le j)
  have lift (j) : u j ≤ M*u j := le_mul_of_one_le_left (up j).le size
  have low (j) : l j ≤ f (a j) := (bd _ _ (ha j)).1
  refine ⟨L,U,fun i => ⟨_,ha _,rfl⟩,fun i => (p _).trans_le (low _),
    fun i => mul_le_mul_of_nonneg_left (bd _ _ (ha _)).2 m.le,
    fun i x hx => ⟨ha' _ _ hx,(bd _ _ hx).2.trans (lift _)⟩,?_,?_,?_⟩
  · intro i x hx
    have e : (0 : Fin (n+2)) < middle i := Nat.succ_pos _
    exact (mul_le_mul_of_nonneg_left (bd _ _ hx).2 r.le).trans
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left r.le size) (up _).le).trans
        ((gap e).le.trans (low _)))
  · intro i x hx
    have e : middle i < Fin.last (n+1) := Nat.succ_lt_succ i.isLt
    unfold U
    rw [← mul_assoc,mul_comm R]
    exact (gap e).le.trans (bd _ _ hx).1
  · intro i j e
    have h : middle i < middle j := Nat.succ_lt_succ e
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right m.le sep)
      (up _).le) ((gap h).trans_le (low _))

end Voronoi.Exponent.Nearest.Series
