import Voronoi.OrderedTriples.Statement

/-!
# The shifts partition the entire square of pairs
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

abbrev Row (A F : Type) (m : ℕ) := (A × F) × (A × F) × (F × Fin m)

def back (s : F) (u : A × F) := (u.1,u.2-s)

omit [Fintype A] [Fintype F] in
theorem back_inj (s : F) : Function.Injective (back (A:=A) s) := by
  intro u w a
  simpa [back,Prod.ext_iff] using a

def triples (p : Plan A F m) : Finset (Row A F m) :=
  univ.filter fun q => mates p.link (back q.2.2.1 q.1) q.2.1

theorem member : (u,v,c) ∈ triples p ↔ p.link u.1 v.1 v.2 = u.2 - c.1 := by
  rw [triples, mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem uv : (u,v,c) ∈ triples p ↔ c.1 = u.2 - p.link u.1 v.1 v.2 := by
  rw [member,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]

theorem uc : (u,v,c) ∈ triples p ↔ v.2 = (p.link u.1 v.1).symm (u.2 - c.1) := by
  rw [member, Equiv.eq_symm_apply]

theorem vc : (u,v,c) ∈ triples p ↔ u.2 = p.link u.1 v.1 v.2 + c.1 := by
  rw [member,eq_sub_iff_add_eq,eq_comm]

end
end Voronoi.OrderedTriples
