import Voronoi.Slabs.Names

/-!
# A parity choice leaves room for an intervening group
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section


open Timeline
variable {ι β : Type} {L : Finset ι} {U : Finset ℕ}
variable {g : ι → ℕ} {a : ι → β} {b : ι → ℝ} {K : ℝ} {i j : ℕ}

def parity (k : ℕ) : Fin 2 := ⟨k%2,Nat.mod_lt _ (by decide)⟩

theorem between (mi : i ∈ U) (mj : j ∈ U) (h : i < j)
    (x : parity (index U i) = parity (index U j)) :
    ∃ k ∈ U, i < k ∧ k < j := by
  by_contra! p
  have t := index_strict U mi mj h
  have v : U.filter (· < j) ⊆ insert i (U.filter (· < i)) := by
    intro k l
    obtain ⟨m,y⟩ := mem_filter.mp l
    rcases lt_trichotomy k i with u|u|u
    · exact mem_insert_of_mem (mem_filter.mpr ⟨m,u⟩)
    · exact mem_insert.mpr (.inl u)
    exact (y.not_ge (p k m u)).elim
  have r : index U j ≤ index U i + 1 := (card_le_card v).trans (card_insert_le ..)
  have f : index U i % 2 = index U j % 2 := congrArg Fin.val x
  omega

def Spaced (L : Finset ι) (a : ι → β) (g : ι → ℕ) (b : ι → ℝ) (K : ℝ) :=
  ∀ ⦃i⦄, i ∈ L → ∀ ⦃j⦄, j ∈ L → a i = a j → g i < g j → K*b i < b j

theorem Spaced.sub {J : Finset ι} (h : Spaced L a g b K) (j : J ⊆ L) :
    Spaced J a g b K :=
  fun _ m _ n => h (j m) (j n)

end
end Voronoi.Slabs
