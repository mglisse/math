import Voronoi.Axial.Ordered

/-!
# Linear density with arbitrary edge orientations
-/

namespace Voronoi.Axial

open Finset Exponent AngularCount Reach
open scoped Classical
noncomputable section

variable {ι : Type} {m n h : ℕ} {a b c d : ι}
variable {V : Finset ι} {E : Finset (ι × ι)}
variable {X : Fin m → ι → ℝ}

def need (n : ℕ) := halves (halves (halves n))

theorem reverse_order (A : AffineOrder X) : AffineOrder (fun i a => -X i a) := by
  intro i j k l r x y u v
  exact neg_lt_neg (A l r (neg_lt_neg_iff.mp u) (neg_lt_neg_iff.mp v))

theorem edge_count (A : AffineOrder X) (B : Blocked E X n)
    (C : Blocked E (fun i a => -X i a) n) (big : need n ≤ m)
    (ends : E ⊆ V ×ˢ V) : E.card ≤ 12 * V.card := by
  let Y (s : Bool) := if s then X else fun i a => -X i a
  let H (d : Bool × Bool) := E.filter (fun e => ∀ k,
    Y d.1 (half big d.2 k) e.1 ≤ Y d.1 (half big d.2 k) e.2)
  have bound (d : Bool × Bool) : (H d).card ≤ 3 * V.card := by
    have sub : H d ⊆ E := filter_subset _ _
    have a : AffineOrder (Y d.1) := by unfold Y; split; exact A; exact reverse_order A
    have b : Blocked E (Y d.1) n := by unfold Y; split; exact B; exact C
    exact ordered_count (a.restrict (half big d.2)) (b.sub sub _) le_rfl (sub.trans ends)
      (fun _ _ h => (mem_filter.mp h).2)
  have cover : E ⊆ univ.biUnion H := by
    rintro ⟨a,b⟩ h
    rcases le_total (X (middle big) a) (X (middle big) b) with u|u
    · obtain ⟨s,w⟩ := persists A big u
      exact mem_biUnion.mpr ⟨(true,s),mem_univ _,mem_filter.mpr ⟨h,w⟩⟩
    · obtain ⟨s,w⟩ := persists A big u
      exact mem_biUnion.mpr ⟨(false,s),mem_univ _,mem_filter.mpr ⟨h,fun k => neg_le_neg (w k)⟩⟩
  refine (card_le_card cover).trans ((Storage.union_card_le univ H (fun d _ => bound d)).trans ?_)
  simp
  omega

end
end Voronoi.Axial
