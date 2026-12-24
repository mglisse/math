import Voronoi.Runs.Prices
import Voronoi.Timeline.Blocks
import Voronoi.Rounding.Recover

/-!
# Ordering simultaneous requests within a block
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A B : α × α → Finset ι} {b n D K L : ℕ}

/-- Every pair has a place in every block. The extra position keeps
the order nonempty even for an empty alphabet. -/
abbrev Slice (α ι : Type) [Fintype α] := ι ×ₗ Fin (Fintype.card (α × α) + 1)

def place (e : α × α) (t : ι) : Slice α ι :=
  toLex (t, ((Fintype.equivFin _) e).castSucc)

def project (u : Slice α ι) : ι := (ofLex u).1

def expand (A : α × α → Finset ι) (e : α × α) := (A e).image (place e)

theorem one_pair {e f : α × α} {u : Slice α ι} (a : u ∈ expand A e)
    (b : u ∈ expand A f) : e = f := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,r⟩ := mem_image.mp b
  exact ((Fintype.equivFin _).injective (Fin.castSucc_injective _
    (congrArg (fun z : Slice α ι => (ofLex z).2) r))).symm

theorem single (A : α × α → Finset ι) : Rounding.Small (expand A) := by
  intro x t
  refine le_trans (b:=1) (card_le_one.mpr ?_) (by decide)
  intro y u z v
  rcases (mem_filter.mp u).2 with a|a <;> rcases (mem_filter.mp v).2 with b|b <;>
    have h := one_pair a b <;> simp only [Prod.mk.injEq] at h <;> grind

variable [Fintype ι]

theorem expanded (p : Rounding.Budget B n K) :
    Rounding.Budget (expand B) n K := by
  intro C P sub h
  have g : Blocks univ univ (project (α:=α) (ι:=ι)) :=
    ⟨fun _ _ => mem_univ _, fun _ _ _ _ => Prod.Lex.monotone_fst _ _⟩
  have s : ∀ e, contract project C e ⊆ B e := by
    intro e t m
    obtain ⟨u,i,rfl⟩ := mem_image.mp m
    obtain ⟨t,z,rfl⟩ := mem_image.mp (sub e i)
    exact z
  have m : mass univ (contract project C) = mass univ C := by
    refine sum_congr rfl fun e _ => card_image_of_injOn ?_
    intro u i v j eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp (sub e i)
    obtain ⟨c,_,rfl⟩ := mem_image.mp (sub e j)
    exact congrArg (place e) (show a = c from eq)
  rw [← m]
  exact (p s (h.contract g (fun _ _ => subset_univ _) (fun _ => subset_univ _))).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => card_image_le)) _)

end
end Voronoi.Runs
