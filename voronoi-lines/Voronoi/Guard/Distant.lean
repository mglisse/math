import Voronoi.Guard.Merge

/-!
# Movement of both contacts away from the center of the annuli
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

abbrev Table (S : Sample R3 χ) (z : Finset S.label → R3) (g : Finset S.label → Finset S.label)
    (ρ : ℝ) (b : ℕ) (T : ℝ) (E : Finset (S.label × S.label)) :=
  GuardGrid.Stack S.M (place S z) S.d g (ρ/100) b T
    (fun (e : ↥E) i => S.Hit i e.val.1 e.val.2)

variable (d : Table S z g ρ b T E)

def side (c : Bool) (t : Fin b) (x y : S.label) :=
  ∃ e : ↥E, S.Hit (d.obs t e) x y ∧
    decide (dist (place S z (d.obs t e)) (place S z d.center) ≤ 100*S.d (d.obs t e)) = c

theorem away (a : ∀ ⦃i⦄, i ∈ S.M → ∀ ⦃x⦄, x ∈ i → dist (S.Q i x) (z i) ≤ S.d i) (m : i ∈ S.M) (h : x ∈ i)
    (l : 100*S.d i < dist (place S z i) (place S z d.center))
    (p : 10*S.d d.center ≤ dist (place S z i) (place S z d.center)) :
    dist (S.Q i x) (z d.center) ∈ Set.Icc (dist (place S z i) (place S z d.center)/2)
      (2*dist (place S z i) (place S z d.center)) := by
  have v := S.positive_d i m
  have u := S.positive_d _ d.atCenter
  have eq : dist (place S z i) (place S z d.center) = dist (z i) (z d.center) := by
    have g : |S.d i-S.d d.center| < dist (place S z i) (place S z d.center) := by
      rw [abs_lt]
      constructor <;> linarith only [v,u,l,p]
    rw [places] at g ⊢
    exact max_eq_left (le_of_not_gt (fun e => g.not_ge (max_le e.le le_rfl)))
  constructor <;> linarith only [eq,l,v,a m h,dist_triangle (S.Q i x) (z i) (z d.center),
    dist_triangle_left (z i) (z d.center) (S.Q i x),dist_comm (z d.center) (S.Q i x)]

theorem moving (a : ∀ ⦃i⦄, i ∈ S.M → ∀ ⦃x⦄, x ∈ i → dist (S.Q i x) (z i) ≤ S.d i) (V : Motion χ) (gap : 400 < T)
    (r : Fin V.need → Fin b) (mono : StrictMono r) :
    Sparse univ (fun x y => ∀ t, side d false (r t) x y) q (V.price V.need (levels S.n)) := by
  let W := S.inUnits (z d.center) one_pos
  refine V.cover q (S:=W) le_rfl (a:=fun t => d.A.lo (r t).succ/2)
    (z:=fun t => 2*d.A.hi (r t).succ) ?_ ?_ ?_ ?_
  · intro t; linarith only [d.A.lo_pos (r t).succ]
  · intro t; linarith only [d.A.lo_pos (r t).succ,d.A.valid (r t).succ]
  · intro t u lt
    linarith only [d.A.gaps (Fin.succ_lt_succ_iff.mpr (mono lt)),mul_lt_mul_of_pos_right gap
      ((d.A.lo_pos (r t).succ).trans_le (d.A.valid (r t).succ))]
  · intro x y g t
    obtain ⟨e,h,c⟩ := g t
    refine ⟨_,⟨h.mem,h.left,h.right,h.ne⟩,?_⟩
    intro w hw
    obtain ⟨l,u⟩ := d.range (r t) e
    obtain ⟨i,j⟩ := away d a h.mem (h.mem_of hw) (lt_of_not_ge (of_decide_eq_false c)) ((d.low _).trans l)
    change ‖(S.inUnits (z d.center) one_pos).Q _ w‖ ∈ _
    rw [Set.mem_Icc,Sample.shift]
    constructor <;> linarith only [l,u,i,j]

end
end Voronoi.Guard
