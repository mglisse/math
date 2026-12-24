import Voronoi.Registers.Position

/-!
# A reference must have the name of every edge using it
-/

namespace Voronoi.Registers

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {α β ι : Type} {z : α → α → β} {H F : Finset (Tag α ι × Tag α ι)}
variable {E : Finset (α × α)} {L C D h b m n q k d : ℕ}

open Log.Cut.Overlap

variable {U : Type} [MetricSpace U] {p : α → ι → U} {v : α → ι → β}
variable {A : α × α → Finset ι} {K : ℝ} {a : Bool} {e : α × α} {i j : ι}
variable {g : α → ι → ℝ}

variable [Nonempty ι] {R : Annuli b K} {o : Tag α ι × Tag α ι}

/-- A different name at the reference would make its distance to every
observation of this pair constant, including at the preliminary observation. -/
theorem reveal (h : Far p v g) (f : Keeps v z A) (pos : 0 < b) (gap : 1 < K)
    (w : Witnessed (point p g) A R o) (a : Bool) :
    v (side a (labels o)) (ref (side a o)) =
      z (side a (labels o)) (side (!a) (labels o)) := by
  obtain ⟨⟨t,m,l⟩,u⟩ := w
  let k := (⟨0,pos⟩ : Fin b)
  obtain ⟨s,r,d⟩ := u k
  have far : R.core < R.lo k := (lt_mul_of_one_lt_left R.core_pos gap).trans_le (R.near k)
  by_contra e
  have b : lengthAt (point p g) o s a ≤ lengthAt (point p g) o t a := by
    have ne : v (side a (labels o)) s ≠ v (side a (labels o)) (ref (side a o)) :=
      fun b => e (b.symm.trans (f r a))
    rw [lengthAt,lengthAt,point,point,point,Prod.dist_eq,Prod.dist_eq,max_eq_right (h.large ne),
      h.same ((f r a).trans (f m a).symm)]
    exact le_max_right _ _
  exact far.not_ge ((d a).1.trans (b.trans (l a)))

theorem erase (h : Far p v g) (f : Keeps v z A) (pos : 0 < b) (gap : 1 < K)
    (w : Witnessed (point p g) A R o) : Witnessed p A R o := by
  have eq {t} (u : t ∈ A (labels o)) (a) :
      lengthAt p o t a = lengthAt (point p g) o t a := by
    have t := (f u a).trans (reveal h f pos gap w a).symm
    rw [lengthAt,lengthAt,point,point,Prod.dist_eq,h.same t,dist_self,max_eq_left dist_nonneg]
  obtain ⟨⟨t,m,l⟩,u⟩ := w
  refine ⟨⟨t,m,fun a => (eq m a).trans_le (l a)⟩,?_⟩
  intro k
  obtain ⟨s,r,d⟩ := u k
  exact ⟨s,r,fun a => by rw [eq r a]; exact d a⟩

theorem fixed (h : Far p v g) (f : Keeps v z A) (pos : 0 < b) (gap : 1 < K)
    (w : ∀ o ∈ H, Witnessed (point p g) A R o) : Fixed H z := by
  refine ⟨fun t => (t.1,v t.1 (ref t)),?_⟩
  intro o m a
  have l := reveal h f pos gap (w o m) a
  rw [name]
  rw [side_label] at l ⊢
  exact Prod.ext rfl l

end
end Voronoi.Registers
