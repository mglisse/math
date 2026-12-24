import Voronoi.Bearing.Read

/-!
# Transferring order between the list and the observations
-/

namespace Voronoi.Bearing

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {F : Fin n → ι → ℝ}

variable {χ : Option ℕ} {S : Sample R3 χ} {a b c d : S.label}
variable {Ω : Finset R3} {F : Fin n → S.label → ℝ}

theorem order (x : Advice S f l z Ω F) (y : |s| = 1)
    (g : Regular f (l p) (z p) ((S.L b).u-(S.L a).u))
    (i : Framed f (l p) (S.L a)) (j : Framed f (l p) (S.L b))
    (h : Cone f (l p) (z p) N α) (w : signed s F p a ≤ signed s F p b) :
    α * ‖(S.L b).u-(S.L a).u‖ ≤ 4*(s*(inner ℝ N (S.L b).u - inner ℝ N (S.L a).u)) := by
  rw [← inner_sub_right]
  apply g.read (direction j i) (x.windows.pos _) h y
  rw [Axial.view_sub,mul_sub]
  exact sub_nonneg.mpr (x.compare y w)

theorem before (x : Advice S f l z Ω F) (y : |s| = 1)
    (g : Regular f (l p) (z p) ((S.L b).u-(S.L a).u))
    (i : Framed f (l p) (S.L a)) (j : Framed f (l p) (S.L b))
    (h : Cone f (l p) (z p) N α) (u : inner ℝ N (S.L a).u = 0)
    (v : 0 < s*inner ℝ N (S.L b).u) : signed s F p a < signed s F p b := by
  by_contra! w
  have t := g.persist (direction j i) (x.windows.pos _) h y
    (by rw [inner_sub_right,u,sub_zero]; exact v)
  rw [Axial.view_sub,mul_sub] at t
  exact (sub_pos.mp t).not_ge (x.compare y w)

theorem edge (x : Advice S f l z Ω F) (y : |s| = 1)
    (i : ∀ p, Framed f (l p) (S.L a)) (j : ∀ p, Framed f (l p) (S.L b))
    (w : ∀ p, ∃ N α, Cone f (l p) (z p) N α ∧ inner ℝ N (S.L a).u = 0 ∧
      0 < s*inner ℝ N (S.L b).u) :
    Reach.Usually 1 (fun p => signed s F p a < signed s F p b) := by
  apply (usually x.windows f ((S.L b).u-(S.L a).u)).imp
  intro p g
  obtain ⟨_,_,h,u,v⟩ := w p
  exact before x y g (i p) (j p) h u v

end
end Voronoi.Bearing
