import Voronoi.Schedules.Start

/-!
# Reading a cut in a coarser order and projecting edges
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section


/-- The order on keys can have ties. One key suffices for all intervals containing a cut. -/
theorem threshold {X K : Type} [Fintype X] [LinearOrder K] [Nonempty K]
    (f : X → K) (t : ℕ) :
    ∃ k, ∀ {x y}, number f x ≤ t → t ≤ number f y → f x ≤ k ∧ k ≤ f y := by
  let S := univ.filter fun x => number f x ≤ t
  by_cases a : S.Nonempty
  · obtain ⟨z,e,h⟩ := S.exists_max_image f a
    exact ⟨f z,fun {_ _} b c =>
      ⟨h _ (mem_filter.mpr ⟨mem_univ _,b⟩),ordered ((mem_filter.mp e).2.trans c)⟩⟩
  exact ⟨Classical.arbitrary K,
    fun {x _} b _ => (a ⟨x,mem_filter.mpr ⟨mem_univ _,b⟩⟩).elim⟩

variable {A F B : Type} {m : ℕ}

def strip (v : A × F × B) : A × F := (v.1,v.2.1)

def extra (p : Plan A F m) (B : Type) (a b : A) :=
  Equiv.prodCongr (p.link a b) (Equiv.refl B)

theorem same {p : Plan A F m} {u v : A × F × B} (a : mates (extra p B) u v) :
    v.2.2 = u.2.2 := by
  unfold mates at a
  have h := congrArg Prod.snd a
  exact h

theorem together {v w : A × F × B} (e : strip v = strip w) (a : v.2.2 = w.2.2) : v = w :=
  Prod.ext (congrArg (Prod.fst (β:=F)) e) (Prod.ext (congrArg (Prod.snd (α:=A)) e) a)

theorem strip_edge {p : Plan A F m} {u v : A × F × B} (a : mates (extra p B) u v) :
    mates p.link (strip u) (strip v) := congrArg Prod.fst a

end
end Voronoi.Schedules
