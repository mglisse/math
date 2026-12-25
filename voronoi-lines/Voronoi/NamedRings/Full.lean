import Voronoi.NamedRings.Events

/-!
# Every named mark is complete at the original time
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}

theorem full [LinearOrder κ] (p : Copies.Names S.M π₀ name f)
    {I : Finset κ} (m : I ∈ S.M.image f) :
    I.card = S.k+2 ∧ ∃ t, Rounding.Flow.Complete (events S π₀ f) I t := by
  obtain ⟨i,a,rfl⟩ := mem_image.mp m
  let z : S.M := ⟨i,a⟩
  let t : Time S := ⟨(S.M.equivFin z).val,Nat.lt_succ_of_le ((S.M.equivFin z).isLt.le.trans S.size)⟩
  have eq : mark S t = i := by
    rw [mark,dif_pos (show t.val < S.M.card from (S.M.equivFin z).isLt)]
    exact congrArg Subtype.val (S.M.equivFin.symm_apply_apply z)
  have w (e : κ × κ) (u : e ∈ two (f i)) : t ∈ events S π₀ f e := by
    rw [events,mem_filter,mem_pairs,eq]
    exact ⟨(p.pair i a e u).1,u⟩
  refine ⟨(p.size i a).trans (S.s.size i a),t,?_⟩
  intro x hx y hy d
  rcases lt_or_gt_of_ne d with l|l
  · exact .inl (w _ (mem_two.mpr ⟨hx,hy,l⟩))
  exact .inr (w _ (mem_two.mpr ⟨hy,hx,l⟩))

end
end Voronoi.NamedRings
