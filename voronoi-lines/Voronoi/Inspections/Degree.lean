import Voronoi.Inspections.Coverage

/-!
# Every cover by live times has a large list
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

variable [Fintype A] [Fintype F]

theorem total (p : Plan A F m) :
    size (mates p.link) univ univ = Fintype.card (A × F) * Fintype.card A := by
  rw [reverse_size]
  have atRight (v : A × F) :
      (univ.filter (flip (mates p.link) v)).card = Fintype.card A := by
    rw [← card_univ]
    exact card_bij' (fun u _ => u.1) (fun a _ => (a,p.link a v.1 v.2))
      (fun _ _ => mem_univ _) (fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (fun _ a => Prod.ext rfl (mem_filter.mp a).2) (fun _ _ => rfl)
  simp [size,atRight]

theorem expensive (p : Plan A F m) (pos : 0 < Fintype.card (A × F))
    (C D : A × F → Finset ℕ) (b : ∀ x, (C x).card ≤ B) (d : ∀ y, (D y).card ≤ B)
    (pay : ∀ x y, mates p.link x y → ∃ t ∈ C x, t ∈ D y ∧ present p.visit m t y) :
    Fintype.card A ≤ 2*B := by
  have g := cover (E:=mates p.link) _ p.trees C D b d (by
    intro x y h
    obtain ⟨t,a,e,l⟩ := pay x y h
    exact ⟨t,a,e,h,l⟩)
  rw [total,← Nat.mul_add,← two_mul] at g
  exact Nat.le_of_mul_le_mul_left g pos

end
end Voronoi.Inspections
