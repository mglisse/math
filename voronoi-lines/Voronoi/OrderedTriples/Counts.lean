import Voronoi.OrderedTriples.Shifts

/-!
# The exact number of completions of any pair
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

theorem uv_count (p : Plan A F m) (u v : A × F) :
    (univ.filter fun c => (u,v,c) ∈ triples p).card = m := by
  suffices (univ.filter fun c => (u,v,c) ∈ triples p).card =
      (univ : Finset (Fin m)).card by simpa
  exact card_bij' (fun c _ => c.2) (fun i _ => (u.2 - p.link u.1 v.1 v.2,i))
    (fun _ _ => mem_univ _) (fun _ _ => mem_filter.mpr ⟨mem_univ _,uv.mpr rfl⟩)
    (fun _ a => Prod.ext (uv.mp (mem_filter.mp a).2).symm rfl) (fun _ _ => rfl)

theorem uc_count (p : Plan A F m) (u : A × F) (c : F × Fin m) :
    (univ.filter fun v => (u,v,c) ∈ triples p).card = Fintype.card A := by
  rw [← card_univ]
  exact card_bij' (fun v _ => v.1) (fun b _ => (b,(p.link u.1 b).symm (u.2 - c.1)))
    (fun _ _ => mem_univ _) (fun _ _ => mem_filter.mpr ⟨mem_univ _,uc.mpr rfl⟩)
    (fun _ a => Prod.ext rfl (uc.mp (mem_filter.mp a).2).symm) (fun _ _ => rfl)

theorem vc_count (p : Plan A F m) (v : A × F) (c : F × Fin m) :
    (univ.filter fun u => (u,v,c) ∈ triples p).card = Fintype.card A := by
  rw [← card_univ]
  exact card_bij' (fun u _ => u.1) (fun a _ => (a,p.link a v.1 v.2 + c.1))
    (fun _ _ => mem_univ _) (fun _ _ => mem_filter.mpr ⟨mem_univ _,vc.mpr rfl⟩)
    (fun _ a => Prod.ext rfl (vc.mp (mem_filter.mp a).2).symm) (fun _ _ => rfl)

end
end Voronoi.OrderedTriples
