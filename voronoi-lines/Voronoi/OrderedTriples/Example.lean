import Voronoi.OrderedTriples.Stars

/-!
# Uniformly repeated pairs with acyclicity at every cut
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

theorem of_plan (p : Plan A F m) (hm : Fintype.card A = m) (N : ℕ)
    (hN : Fintype.card A * Fintype.card F = N) :
    Example (A × F) (A × F) (F × Fin m) m N (triples p) (time p) where
  left := by rw [Fintype.card_prod,hN]
  right := by rw [Fintype.card_prod,hN]
  third := by rw [Fintype.card_prod,Fintype.card_fin,←hm,mul_comm,hN]
  total := by rw [length,hN]
  ordered := number_inj _
  xy u v := by
    convert uv_count p u v using 1
    congr 1
    ext
    simp
  xz u c := by
    convert (uc_count p u c).trans hm using 1
    congr 1
    ext
    simp
  yz v c := by
    convert (vc_count p v c).trans hm using 1
    congr 1
    ext
    simp
  forest := live_forest p
  stars := stars p
  single := single p

/-- This is a purely combinatorial example. No lines are assumed or produced. -/
theorem full (r k : ℕ) (hk : 0 < k) :
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
      (T : Finset (X × Y × Z)) (f : X × Y × Z → ℕ),
      Example X Y Z (2^r) (growth (2^r) r * k) T f := by
  letI : NeZero ((2:ℕ)^r) := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨F,_,_,e,⟨p⟩⟩ := many_plans (Fin (2^r)) r k hk
  refine ⟨_,_,_,_,_,_,_,_,of_plan p (Fintype.card_fin _) _ ?_⟩
  simpa only [Fintype.card_fin] using e

end
end Voronoi.OrderedTriples
