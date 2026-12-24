import Voronoi.Heavy.Count

/-!
# Paying for a pair recorded at a bounded number of nodes
-/

namespace Voronoi.Portions

open Finset Heavy
open scoped Classical
noncomputable section

variable {α γ κ ι β : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {A : Finset ι} {U : Finset κ} {s l r : ι → κ} {p : κ → α × α}
variable {x y z : ι → α} {v w : γ} {f : ι → γ} {g : ι → β}
variable {b h D K L M : ℕ}

/-- The portion of the family assigned to node v. -/
def part (A : Finset ι) (f : ι → γ) (v : γ) := A.filter fun i => f i = v

def read [DecidableEq β] (A : Finset ι) (f : ι → γ) (g : ι → β) (v : γ) :=
  (part A f v).image g

def places (A : Finset ι) (f : ι → γ) (s : ι → κ) (k : κ) :=
  (A.filter fun i => s i = k).image f

omit [Fintype γ] [PartialOrder γ] in
theorem seen {i : ι} (h : i ∈ A) (f : ι → γ) (s : ι → κ) :
    f i ∈ places A f s (s i) :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

omit [PartialOrder γ] [Fintype γ] in
theorem charge {T : Finset γ} [DecidableEq β] {p₀ : κ → β} (cover : ∀ i ∈ A, s i ∈ U) (same : ∀ i ∈ A, g i = p₀ (s i))
    (cost : ∀ k ∈ U, (places A f s k).card ≤ M) :
    ∑ v ∈ T, (read A f g v).card ≤ M * U.card := by
  have sub (v) : read A f g v ⊆ (U.filter fun k => v ∈ places A f s k).image p₀ := by
    intro w h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    obtain ⟨a,rfl⟩ := mem_filter.mp m
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨cover i a,seen a _ _⟩,(same i a).symm⟩
  refine le_trans (sum_le_sum fun v _ => (card_le_card (sub v)).trans card_image_le) ?_
  simp_rw [card_filter]
  rw [sum_comm]
  have z := sum_le_sum cost
  rw [sum_const,smul_eq_mul,mul_comm U.card] at z
  exact le_trans (sum_le_sum fun k _ => by
    rw [← card_filter]; exact card_le_card fun _ h => (mem_filter.mp h).2) z

def edge (x y : ι → α) (i : ι) := (x i,y i)

def labels (A : Finset ι) (f : ι → γ) (x y : ι → α) (v : γ) :=
  read A f x v ∪ read A f y v

omit [Fintype α] [Fintype γ] [PartialOrder γ] in
theorem ends (A : Finset ι) (f : ι → γ) (x y : ι → α) :
    Ends (read A f (edge x y)) (labels A f x y) := by
  intro v e l
  obtain ⟨i,a,rfl⟩ := mem_image.mp l
  exact ⟨mem_union_left _ (mem_image_of_mem x a),mem_union_right _ (mem_image_of_mem y a)⟩

omit [Fintype α] [Fintype γ] [PartialOrder γ] in
theorem paid (A : Finset ι) (f : ι → γ) (x y z : ι → α) (v : γ) :
    (labels A f x y v).card ≤
    (read A f (edge x z) v).card + (read A f (edge y z) v).card := by
  have sub (u : ι → α) : read A f u v ⊆ (read A f (edge u z) v).image Prod.fst := by
    intro w l
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨edge u z i,mem_image_of_mem (edge u z) m,rfl⟩
  exact (card_union_le ..).trans (Nat.add_le_add ((card_le_card (sub x)).trans card_image_le)
    ((card_le_card (sub y)).trans card_image_le))

end
end Voronoi.Portions
