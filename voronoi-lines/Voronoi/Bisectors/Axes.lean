import Voronoi.Bisectors.Balance

/-!
# Axes of the bisector including the parallel case
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

def switch (f : Frame R3) : Frame R3 where
  N := f.N
  T := f.e
  e := f.T
  normN := f.normN
  normT := f.norme
  norme := f.normT
  NT := f.Ne
  Ne := f.NT
  Te := by rw [real_inner_comm,f.Te]
  split X := by rw [add_right_comm]; exact f.split _

theorem basis_pair (n : 0 < ‖U‖) (t : 0 < ‖V‖) (p : inner ℝ U V = 0) :
    ∃ f : Frame R3, U = ‖U‖ • f.N ∧ V = ‖V‖ • f.T := by
  have g : inner ℝ (Frame.direction U) (Frame.direction V) = 0 := by
    rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,p]
    ring
  obtain ⟨f,x,y,_⟩ := Frame.euclidean.with_axes (Frame.dir_unit n) (Frame.dir_unit t) g 0
  exact ⟨f,by rw [x]; exact Frame.dir_eq n,by rw [y]; exact Frame.dir_eq t⟩

theorem perpendicular (h : U = ‖U‖ • V) (n : 0 < ‖U‖) (p : inner ℝ U H = 0) :
    inner ℝ H V = 0 := by
  have u := congrArg (fun x => inner ℝ x H) h
  dsimp only at u
  rw [p,real_inner_smul_left,real_inner_comm H V] at u
  exact (mul_eq_zero.mp u.symm).resolve_left n.ne'

theorem axes (n : 0 < ‖U‖) (p : inner ℝ U V = 0)
    (u : inner ℝ U H = 0) (v : inner ℝ V H = 0) (m : V ≠ 0 ∨ H ≠ 0) :
    ∃ (f : Frame R3) (r : ℝ), U = ‖U‖ • f.N ∧ V = ‖V‖ • f.T ∧ H = r • f.e := by
  by_cases z : V = 0
  · have x := norm_pos_iff.mpr (m.resolve_left (not_not.mpr z))
    obtain ⟨f,a,b⟩ := basis_pair n x u
    exact ⟨switch f,‖H‖,a,by simp [z],b⟩
  have l := norm_pos_iff.mpr z
  obtain ⟨f,a,b⟩ := basis_pair n l p
  refine ⟨f,inner ℝ H f.e,a,b,?_⟩
  simpa only [perpendicular a n u,perpendicular b l v,zero_smul,zero_add] using f.split H

theorem separate (p : a.foot X ≠ b.foot X) (O : R3) :
    a.u-b.u ≠ 0 ∨ a.foot O-b.foot O ≠ 0 := by
  by_contra! h
  obtain ⟨x,y⟩ := h
  have e := sub_eq_zero.mp x
  have k := sub_eq_zero.mp y
  simp only [Site.foot,Site.atStation,Site.station,e,add_left_inj] at k
  apply p
  simp only [Site.foot,Site.atStation,Site.station,e,k]

end
end Voronoi.Bisectors
