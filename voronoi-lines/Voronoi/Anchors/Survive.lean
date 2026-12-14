import Voronoi.Anchors.Tilt

/-!
# Transporting the angle steps to the prepared sample
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

open Height

theorem Turn.distance (v : Turn N M' S) (O : R3)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (gap : 16*β S N j ≤ β S N i) :
    dist ((S.inUnits O one_pos).W M' i) ((S.inUnits O one_pos).W M' j)
      ∈ Set.Icc (β S N i/2) (3*β S N i) := by
  have move (t) : (S.inUnits O one_pos).X t = S.X t-O := by
    change Site.moved O 1 (S.X t) = _
    rw [Site.moved,inv_one,one_smul]
  rw [dist_eq_norm,Sample.W,Sample.W,move,move,← map_sub,sub_sub_sub_cancel_right]
  exact v.estimate hi hj gap

/-- After reserving the first step, use the next step for the core and
all subsequent steps for the annuli. -/
theorem Turn.survive (v : Turn N M' S) (O : R3) (κ : ℝ)
    (p : Positive N S) (A : Series S (β S N) (b+1+1) (max 16 (6*κ))) :
    ∃ j, ∃ w : Annuli b κ, ∀ ⦃x y⦄, x < y → A.record x y →
      w.record (occurrences S.M) ((S.inUnits O one_pos).W M') j x y := by
  obtain ⟨j,hj⟩ := A.full 0
  let B := thin p A Fin.succ (fun _ _ lt => Fin.succ_lt_succ_iff.mpr lt) (le_max_right 16 (6*κ))
  obtain ⟨l,u,pos,le,gaps,band⟩ := B.bounds p
  have up (t) := (pos t).trans_le (le t)
  have f (t : Fin (b+1)) (i) (hi : i ∈ B.part t) :
      dist ((S.inUnits O one_pos).W M' i) ((S.inUnits O one_pos).W M' j)
        ∈ Set.Icc (l t/2) (3*u t) := by
    have e := (mul_le_mul_of_nonneg_right (le_max_left 16 (6*κ)) (p j (A.sub _ hj)).le).trans
      (A.gaps (Fin.succ_pos t) j hj i hi).le
    obtain ⟨a,b⟩ := v.distance O (B.sub _ hi) (A.sub _ hj) e
    obtain ⟨c,d⟩ := band _ _ hi
    exact ⟨by linarith only [a,c],by linarith only [b,d]⟩
  let w : Annuli b κ := {
    core := 3*u 0
    lo := fun t => l t.succ/2
    hi := fun t => 3*u t.succ
    core_pos := mul_pos (by norm_num) (up _)
    lo_pos := fun _ => half_pos (pos _)
    valid := fun t => by linarith only [le t.succ,pos t.succ]
    near := fun t => by linarith only [gaps (Fin.succ_pos t)]
    gaps := fun {t r} lt => by linarith only [gaps (Fin.succ_lt_succ_iff.mpr lt)] }
  refine ⟨j,w,?_⟩
  intro x y xy g
  constructor
  · obtain ⟨i,hi,z⟩ := g (Fin.succ 0)
    exact ⟨i,mem_occurrences.mpr ⟨z.mem,mem_two.mpr ⟨z.left,z.right,xy⟩⟩,(f 0 i hi).2⟩
  intro t
  obtain ⟨i,hi,z⟩ := g t.succ.succ
  exact ⟨i,mem_occurrences.mpr ⟨z.mem,mem_two.mpr ⟨z.left,z.right,xy⟩⟩,f t.succ i hi⟩

end
end Voronoi.Anchors
