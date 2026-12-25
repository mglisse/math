import Voronoi.KeyNet.Rounding

/-!
# A single system of boxes for all contacts
-/

namespace Voronoi.KeyNet

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

structure Boxes (S : Sample R3 (some d)) (D : ℝ) (p : Finset S.label → R3) : Prop where
  pos : 0 < D
  short : ∀ i ∈ S.M, S.d i ≤ D
  near : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) (p i) ≤ 2*D
  gap : ∀ i ∈ S.M, ∀ j ∈ S.M, 0 < dist (p i) (p j) → D ≤ 4000*dist (p i) (p j)

theorem boxes (h : 0 < D) (v : ∀ i ∈ S.M, S.d i ≤ D) : ∃ p, Boxes S D p := by
  obtain ⟨x,u⟩ := S.choose_role 0
  let f := fun i => S.Q i (x i)
  have w : Grouping.Spacing S.M f (fun _ => D) (fun _ => D) :=
    ⟨fun _ _ => h,fun _ _ => le_rfl,fun _ _ _ _ => le_add_of_nonneg_right dist_nonneg,
      fun _ _ _ _ b _ => by linarith only [b,h]⟩
  obtain ⟨p,r⟩ := round w
  refine ⟨p,h,v,?_,r.gap⟩
  intro i m y l
  have b : dist (S.Q i y) (f i) ≤ D := by
    rw [dist_eq_norm]
    exact (Aspect.span m (u _ m).1 l).trans (v _ m)
  exact (dist_triangle _ (f i) _).trans (by linarith only [b,r.near _ m,h])

end
end Voronoi.KeyNet
