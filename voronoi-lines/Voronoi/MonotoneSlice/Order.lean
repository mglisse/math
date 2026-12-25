import Voronoi.OrderedLayers.Crossing
import Voronoi.Interleave.Cost
import Voronoi.Reach.Median

/-!
# Comparison words for spans in a straight sequence of orders
-/

namespace Voronoi.MonotoneSlice

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap Reach Interleave OrderedLayers
open scoped Classical
noncomputable section

variable {α β : Type} {k r n b h : ℕ}
variable {V : Bool → α → β} {E F : Finset α}
variable {a : Bool} {e f : α} {X : Fin b → Scene β h} {W : Finset (Fin b)}

theorem compare (up : ∀ i, Up (X i) (V false) (V true) E)
    (s : SimplePair (V false) (V true) E) (m : e ∈ E) (n : f ∈ E)
    (ne : e ≠ f) (eq : V a e = V a f) :
    ∃ x y, x ≠ y ∧ ∀ i, earlier (heights X V i) e f ↔ (X i).r x < (X i).r y := by
  have t (i) : earlier (heights X V i) e f ↔ heights X V i e < heights X V i f :=
    ⟨fun z => z.resolve_right fun w => distinct (up i) s m n eq ne w.1,Or.inl⟩
  cases a
  · refine ⟨V true e,V true f,fun u => ne (s m n eq u),?_⟩
    intro i
    have l := up i m
    rw [t]
    unfold heights Interleave.length Interleave.span
    rw [eq] at l ⊢
    omega
  refine ⟨V false f,V false e,fun u => ne (s m n u.symm eq),?_⟩
  intro i
  have l := up i n
  rw [t]
  unfold heights Interleave.length Interleave.span
  rw [eq]
  omega

theorem once (p : Straight X) (up : ∀ i, Up (X i) (V false) (V true) E)
    (s : SimplePair (V false) (V true) E) (m : e ∈ E) (n : f ∈ E)
    (ne : e ≠ f) (eq : V a e = V a f) :
    Once W (heights X V) e f := by
  obtain ⟨x,y,d,t⟩ := compare up s m n ne eq
  rcases W.eq_empty_or_nonempty with w|w
  · subst W
    exact .inl (by simp)
  let u := W.min' w
  rcases ((X u).inj.ne d).lt_or_gt with l|l
  · exact .inl fun i a j _ z h => (t _).mpr (p (min'_le _ _ a) z l ((t _).mp h))
  refine .inr fun i c j _ z h => (t _).mpr ?_
  rcases ((X j).inj.ne d).lt_or_gt with r|r
  · exact r
  exact ((t _).mp h).not_gt (p (min'_le _ _ c) z l r) |>.elim

end
end Voronoi.MonotoneSlice
