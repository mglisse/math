import Voronoi.Rate.Normals

/-!
# Uniform cost of the full counting program
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

open Exponent.Budget

theorem large_diameter (big : 1 ≤ C) : Fits (fun _ => LargeDiameter C) := by
  obtain ⟨N,p,components⟩ := lifted
  have one : Fits (fun _ => LargeDiameter.Close C) := by
    refine (bounded_terminal big).bands (Magn.const 804)
      ((Poly.const 2).mul p.lifted) p.lifted.liftedCost ?_
    intro q S s
    refine ⟨S.d,S.positive_d,?_,fun U h w =>
      represents (show BoundedBand C (S.within U h) from ⟨s.1.sub h,w⟩)⟩
    intro a
    have d := a.advancing Forward.f (components q) le_rfl (c:=1/4) (C:=201)
      (by norm_num) (by norm_num) (by norm_num) s.1.1 (LargeDiameter.advance s)
    exact d.grow (Nat.le_mul_of_pos_right _ (levels_pos S.n))
  refine one.mesh (C+201) (by norm_num : (0:ℝ) < 1/16) ?_
  intro _ S s
  exact ⟨LargeDiameter.view S,s.bounded,fun _ h near => represents ⟨s.sub h,near⟩⟩

theorem cutoff (big : 1 ≤ C) (small : Fits (fun _ => SmallDiameter C)) :
    Fits (fun _ => Positioned) := by
  refine (large_diameter big).dichotomy small ?_
  intro _ S s
  let c := fun i => decide (S.r i ≤ C*S.d i)
  refine ⟨c,?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases a : S.r i ≤ C*S.d i
  · refine .inl ⟨s.sub sub,?_⟩
    intro j hj
    have e : c j = c i := (S.inside (f:=c) (i:=i) (j:=j)).mp hj |>.2
    exact of_decide_eq_true (e.trans (decide_eq_true a))
  · refine .inr ⟨s.sub sub,?_⟩
    intro j hj
    have e : c j = c i := (S.inside (f:=c) (i:=i) (j:=j)).mp hj |>.2
    exact lt_of_not_ge (of_decide_eq_false (e.trans (decide_eq_false a)))

theorem positioned : Fits (fun _ => Positioned) := by
  obtain ⟨P⟩ := polar_stage
  let p := P.test 0
  obtain ⟨H₀,s⟩ := orders P (C:=2*p.width+403) (by linarith only [p.large_width])
  let H := max H₀ (2*(2*p.width+202))
  have cap : 2*(2*p.width+202) ≤ H := le_max_right _ _
  exact cutoff (C:=H) (by linarith only [cap,p.large_width])
    (normal_stage P cap (s H (le_max_left _ _)))

theorem positions : Fits (fun _ => Positions.Ready) := by
  obtain ⟨N,p,components⟩ := lifted
  refine positioned.spatial (by norm_num : (0:ℝ) < 10) p.lifted p.lifted.liftedCost ?_
  intro q S s
  obtain ⟨x,g,spread,G⟩ := s
  refine ⟨x ∘ g,?_,fun i _ => Positions.terminal spread G i⟩
  intro i hi a
  exact (Positions.early Forward.f (components q) spread G hi a).grow (Nat.le_mul_of_pos_right _ (levels_pos S.n))

theorem all_samples : Fits (fun _ _ => True) := by
  refine positions.group ?_
  intro _ S _
  obtain ⟨i,p⟩ := S.choose_role 0
  let x := fun j => S.Q j (i j)
  refine ⟨x,fun j => 100*S.d j,fun _ hj =>
    mul_pos (by norm_num) (S.s.mark _ hj).pos,?_⟩
  intro c u _ g G
  refine ⟨x,g,?_,G⟩
  intro j hj y hy
  have m := (S.inside (f:=c) (i:=u) (j:=j)).mp hj |>.1
  exact (S.s.mark j m).spread _ hy _ (p j m).1

end Voronoi.Rate
