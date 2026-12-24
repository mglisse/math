import Voronoi.Schedules.Degree

/-!
# A finite forest with an edge has two leaves
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {X Y Z W : Type} {E : X → Y → Prop} {S : Finset X} {T : Finset Y}

/-- We allow one right vertex of degree one, keeping degree at least two
everywhere else. This already forces a cycle. -/
theorem Forest.leaves (h : Forest E) (t : T.Nonempty) (root : Y)
    (l : ∀ x ∈ S, Two T (E x))
    (r : ∀ y ∈ T, y ≠ root → Two S (fun x => E x y))
    (g : ∀ y ∈ T, ∃ x ∈ S, E x y) : False := by
  have b := h.bound (S:=S) (T:=T) (by have := card_pos.mpr t; omega)
  have a := large_size l
  have n : size (flip E) T S + 1 ≥ 2*T.card := by
    by_cases v : root ∈ T
    · have e := card_erase_add_one v
      have q := large_size (S:=T.erase root) (E:=flip E) (T:=S)
        (fun y m => r y (mem_erase.mp m).2 (mem_erase.mp m).1)
      have eq := add_sum_erase T (fun y => (S.filter fun x => E x y).card) v
      change (S.filter fun x => E x root).card +
        size (flip E) (T.erase root) S = size (flip E) T S at eq
      obtain ⟨x,m,k⟩ := g root v
      have z : 0 < (S.filter (fun x => E x root)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨m,k⟩⟩
      omega
    · exact (large_size (E:=flip E) (T:=S)
        (fun y m => r y m (fun e => v (e ▸ m)))).trans (Nat.le_succ _)
  rw [← reverse_size] at n
  omega

theorem Forest.pull {D : Z → W → Prop} (h : Forest E) (f : Z → X) (g : W → Y)
    (maps : ∀ x y, D x y → E (f x) (g y))
    (l : ∀ x y z, D x y → D x z → g y = g z → y = z)
    (r : ∀ x y z, D x z → D y z → f x = f y → x = y) : Forest D := by
  intro A B p a b
  refine h (A.image f) (B.image g) (p.image _) ?_ ?_
  · intro x m
    obtain ⟨x,u,rfl⟩ := mem_image.mp m
    exact (a x u).image (f:=g)
      (fun y v e => ⟨mem_image_of_mem _ v,maps _ _ e⟩) (fun _ _ _ _ => l _ _ _)
  · intro y m
    obtain ⟨y,u,rfl⟩ := mem_image.mp m
    exact (b y u).image (f:=f)
      (fun x v e => ⟨mem_image_of_mem _ v,maps _ _ e⟩) (fun _ _ _ _ => r _ _ _)

end
end Voronoi.Schedules
