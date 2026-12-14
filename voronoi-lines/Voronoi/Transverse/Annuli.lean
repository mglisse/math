import Voronoi.Transverse.Distance

/-!
# The two tests picked out by spatial annuli
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}
variable {A : Annuli b K}

def observe (S : Sample R3) (z : Finset S.label → R3) (g : Finset S.label → Finset S.label)
    (j : Finset S.label) (A : Annuli b K) (e : Bool) (t : Fin b) (x y : S.label) : Prop :=
  ∃ i, S.Hit i x y ∧
    dist (reprPt S z g i) (reprPt S z g j) ∈ Set.Icc (A.lo t) (A.hi t) ∧
    decide (dist (reprPt S z g i) (reprPt S z g j) ≤ 100*S.d i) = e

namespace Places
variable (a : Places S X₀ g₀)
include a

theorem moving (hj : j ∈ S.M) (V : Motion) (gap : 400 < K)
    (z : Fin V.need → Fin b) (mono : StrictMono z)
    (reserved : ∀ t, 10*S.d (g₀ j) ≤ A.lo (z t)) :
    Sparse univ (fun x y => ∀ t, observe S X₀ g₀ j A false (z t) x y) q
      (V.price V.need (levels S.n)) := by
  let T := S.inUnits (X₀ (g₀ j)) one_pos
  refine V.cover q (S:=T) le_rfl (a:=fun t => A.lo (z t)/2)
    (z:=fun t => 2*A.hi (z t)) ?_ ?_ ?_ ?_
  · intro t; linarith only [A.lo_pos (z t)]
  · intro t; linarith only [A.lo_pos (z t),A.valid (z t)]
  · intro t u lt
    linarith only [A.gaps (mono lt),mul_lt_mul_of_pos_right gap
      ((A.lo_pos (z t)).trans_le (A.valid (z t)))]
  · intro x y g t
    obtain ⟨i,h,⟨l,r⟩,e⟩ := g t
    refine ⟨i,⟨h.mem,h.left,h.right,h.ne⟩,?_⟩
    intro w hw
    obtain ⟨v,u⟩ := a.far h.mem hj rfl ((A.lo_pos _).trans_le l)
      (lt_of_not_ge (of_decide_eq_false e)) ((reserved t).trans l) w (h.mem_of hw)
    change ‖(S.inUnits (X₀ (g₀ j)) one_pos).Q i w‖ ∈ _
    rw [Set.mem_Icc,Sample.shift]
    constructor <;> linarith only [l,r,v,u]

theorem widths (hj : j ∈ S.M) (sep : Separated τ S)
    (test : ∀ T : Sample R3, Positioned T → Separated τ T →
      ∀ C : Series T T.d n R, Sparse univ C.record q (f (levels T.n)))
    (p : 1 ≤ R) (gap : 4000*R < K) (z : Fin n → Fin b) (mono : StrictMono z) :
    Sparse univ (fun x y => ∀ t, observe S X₀ g₀ j A true (z t) x y) q
      (f (levels S.n)) := by
  let G := fun x y => ∀ t, observe S X₀ g₀ j A true (z t) x y
  by_cases ne : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => ne ⟨x,y,h⟩
  let T := S.inUnits (X₀ (g₀ j)) one_pos
  let U := S.M.filter fun i => ∀ l ∈ i, dist (S.Q i l) (X₀ (g₀ j)) ≤ 201*S.d i
  have sub : U ⊆ T.M := filter_subset _ _
  let Y := T.within U sub
  have eq (i) : T.d i = S.d i := div_one _
  have fit : Positioned Y := by
    intro i hi l hl
    change ‖(S.inUnits (X₀ (g₀ j)) one_pos).Q i l‖ ≤ 201*T.d i
    rw [Sample.shift,eq]
    exact (mem_filter.mp hi).2 l hl
  let part := fun t => S.M.filter fun i => A.lo (z t) ≤ 100*S.d i ∧ S.d i ≤ 40*A.hi (z t)
  obtain ⟨C,c⟩ := retain (S:=T) (K:=R) sub part ne (by
    intro x y g t
    obtain ⟨i,h,⟨l,r⟩,e⟩ := g t
    have d := of_decide_eq_true e
    have v := (A.lo_pos _).trans_le l
    have hi := (a.apart h.mem hj v).1.trans (mul_le_mul_of_nonneg_left r (by norm_num))
    exact ⟨i,mem_filter.mpr ⟨h.mem,l.trans d,hi⟩,
      mem_filter.mpr ⟨h.mem,a.near h.mem hj rfl v d⟩,h.mem,h.left,h.right,h.ne⟩)
    (by
      intro t u lt i hi _ k hk _
      rw [eq,eq]
      have pi := mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.2
        (by linarith only [p] : 0 ≤ R)
      have ag := mul_lt_mul_of_pos_right gap ((A.lo_pos (z t)).trans_le (A.valid (z t)))
      linarith only [pi,ag,A.gaps (mono lt),(mem_filter.mp hk).2.1])
  exact (test Y fit ((sep.shift _).sub sub) C).mono c

end Places

end
end Voronoi.Transverse
