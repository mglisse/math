import Voronoi.Bisectors.Axes

/-!
# Normal coordinates for two sites
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

/-- s and d are the lengths of the sum and difference of the
two oriented unit directions. r is the signed common perpendicular. -/
structure Data (a b : Site R3) (O : R3) (f : Frame R3) (s d r : ℝ) : Prop where
  tie : a.score O = b.score O
  plus : a.u + b.u = s • f.N
  minus : a.u - b.u = d • f.T
  chord : a.foot O - b.foot O = r • f.e
  positive : 0 < s
  order : d ≤ s
  zero : 0 ≤ d
  live : d ≠ 0 ∨ r ≠ 0

theorem data (h : 0 ≤ inner ℝ a.u b.u) (p : a.foot X ≠ b.foot X) :
    ∃ (O : R3) (f : Frame R3) (s d r : ℝ), Data a b O f s d r := by
  obtain ⟨O,e⟩ := balance h
  have n : 0 < ‖a.u+b.u‖ := by
    have g : 0 < ‖a.u+b.u‖^2 := by
      rw [norm_add_sq_real,a.unit,b.unit]
      linarith
    exact (norm_nonneg _).lt_of_ne (fun i => g.ne' (by rw [← i]; norm_num))
  have o : ‖a.u-b.u‖ ≤ ‖a.u+b.u‖ := by
    apply le_of_sq_le_sq _ n.le
    rw [norm_sub_sq_real,norm_add_sq_real]
    linarith
  have perp : inner ℝ (a.u+b.u) (a.u-b.u) = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,Site.direction_sq,Site.direction_sq,
      real_inner_comm a.u b.u]
    ring
  obtain ⟨f,r,i,j,k⟩ := axes n perp
    (by rw [inner_add_left,e.first,e.second,add_zero])
    (by rw [inner_sub_left,e.first,e.second,sub_zero]) (separate p O)
  refine ⟨O,f,_,_,r,e.tie,i,j,k,n,o,norm_nonneg _,?_⟩
  exact (separate p O).imp (norm_ne_zero_iff.mpr) fun l z => l (by rw [k,z,zero_smul])

theorem Data.normal (g : Data a b O f s d r) : inner ℝ a.u f.e = 0 := by
  have u := congrArg (fun x => inner ℝ x f.e) g.plus
  have v := congrArg (fun x => inner ℝ x f.e) g.minus
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,f.Ne,f.Te,mul_zero] at u v
  linarith

end
end Voronoi.Bisectors
