import Voronoi.ContactOrder.Parts
import Voronoi.Exponent.GroupNet

/-!
# Grouping edges at one scale by the diameter of each incident family
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

open Timeline Endpoint

variable {α β ι : Type} [Fintype α] {L C D n m : ℕ}
variable {E F : Finset (α × α)} {p : α → ℕ}

open Spatial
variable {X : Type} [MetricSpace X] {δ K : ℝ}

def incident (E : Finset (α × α)) (f : α × α → X) (r : ℝ) :=
  ∀ a : Bool, ∀ e ∈ E, ∀ z ∈ E, side a e = side a z → dist (f e) (f z) ≤ r

theorem boxes (h : 0 < δ) (pack : Packing X (K+1) D)
    {f : α × α → X} (near : incident E f (K*δ))
    (pay : ∀ F ⊆ E, F.Nonempty → (∀ e ∈ F, ∀ w ∈ F, dist (f e) (f w) ≤ δ) → Cheap F C) :
    Cheap E (C*(2*(D*2))) := by
  let s := fun _ : α × α => 500*δ
  have sp : Grouping.Spacing E f s s := by
    refine ⟨fun _ _ => by unfold s; positivity,fun _ _ => le_rfl,?_,?_⟩
    · exact fun _ _ _ _ => le_add_of_nonneg_right dist_nonneg
    · intro e _ w _ a _
      unfold s at *
      linarith only [a,h]
  obtain ⟨T,g,u⟩ := sp.centers (Subset.refl E)
  have fine (e) (m : e ∈ E) : dist (f e) (f (g e)) ≤ δ/2 := by
    have l := u.close _ m
    unfold s at l
    linarith only [l]
  have code (e) (m : e ∈ E) (w) (m' : w ∈ E) :
      dist (f (g e)) (f (g w)) ≤ dist (f e) (f w) + δ := by
    linarith only [fine e m,fine w m',dist_triangle_left (f (g e)) (f (g w)) (f e),
      dist_triangle (f e) (f w) (f (g w))]
  refine by_code (f ∘ g) ?_ (fun F sub ne eq => pay F sub ne ?_)
  · intro a x
    let B := values E (f ∘ g) a x
    have src (y) (hy : y ∈ B) : ∃ w ∈ E, side a w = x ∧ f (g w) = y := by
      obtain ⟨w,z,rfl⟩ := mem_image.mp hy
      exact ⟨w,(mem_filter.mp z).1,(mem_filter.mp z).2,rfl⟩
    rcases B.eq_empty_or_nonempty with z|⟨y,hy⟩
    · change B.card ≤ _
      simp [z]
    obtain ⟨w,v,r,rfl⟩ := src y hy
    refine pack 2 δ h (f (g w)) B ?_ ?_
    · intro p hp
      obtain ⟨e,m,q,rfl⟩ := src p hp
      linarith only [code e m w v, near a e m w v (q.trans r.symm)]
    · intro P sub size
      obtain ⟨p,hp,q,hq,d⟩ := one_lt_card.mp (show 1 < P.card by omega)
      obtain ⟨i,hi,_,rfl⟩ := src p (sub hp)
      obtain ⟨j,hj,_,rfl⟩ := src q (sub hq)
      have t := u.sep _ (u.chosen i hi) _ (u.chosen j hj) (fun e => d (congrArg f e))
      unfold s at t
      linarith only [t,dist_le hp hq]
  · intro e v w z
    have t : f (g e) = f (g w) := eq e v w z
    have l := fine e (sub v)
    rw [t] at l
    linarith only [l,fine w (sub z),dist_triangle_right (f e) (f w) (f (g w))]

end
end Voronoi.ContactOrder
