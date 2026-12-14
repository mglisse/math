import Voronoi.Exponent.GroupStage

/-!
# Reduction to marks satisfying (24)

This includes both the graph test at every early stop in §6.1 and
the transformation of the marks and lines on every terminal group.
Only the bounded component hypothesis from §3.1 is needed at this step.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Budget
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q N : ℕ}

def Positioned (S : Sample E χ) : Prop :=
  ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*S.d i

namespace Positions

def Ready (S : Sample E χ) : Prop :=
  ∃ (x : Finset S.label → E) (g : Finset S.label → Finset S.label),
    (∀ i ∈ S.M, ∀ y ∈ i, dist (S.Q i y) (x i) ≤ S.d i) ∧
    Grouping.Class S.M x (fun i => 100*S.d i) g

variable {S : Sample E χ} {x : Finset S.label → E} {g : Finset S.label → Finset S.label}

theorem at_origin (spread : ∀ i ∈ S.M, ∀ y ∈ i, dist (S.Q i y) (x i) ≤ S.d i)
    (G : Grouping.Class S.M x (fun i => 100*S.d i) g) (i : Finset S.label) :
    Positioned ((S.piece (x ∘ g) i).inUnits (x (g i)) one_pos) := by
  intro j hj y hy
  obtain ⟨m,e⟩ := S.inside (f:=x ∘ g) (i:=i) (j:=j) |>.mp hj
  change x (g j) = x (g i) at e
  change ‖(S.inUnits (x (g i)) one_pos).Q j y‖ ≤ 201*(S.d j/1)
  rw [div_one,← e]
  change ‖((S.L y).inUnits (x (g j)) 1).foot (Site.moved (x (g j)) 1 (S.X j))‖ ≤ _
  rw [Site.moved,inv_one,one_smul]
  exact G.foot_inner m rfl (spread j m y hy)

theorem terminal (spread : ∀ i ∈ S.M, ∀ y ∈ i, dist (S.Q i y) (x i) ≤ S.d i)
    (G : Grouping.Class S.M x (fun i => 100*S.d i) g) (i : Finset S.label) :
    Represents Positioned (S.piece (x ∘ g) i) := by
  apply Sample.represents_inUnits _ (x (g i)) one_pos
  exact at_origin spread G i

theorem early_with {rate K : ℝ} (test : LiftedSlice.MovingTest E q rate χ) (gap : 4*rate < K)
    (spread : ∀ i ∈ S.M, ∀ y ∈ i, dist (S.Q i y) (x i) ≤ S.d i)
    (G : Grouping.Class S.M x (fun i => 100*S.d i) g) {i : Finset S.label} (hi : i ∈ S.M)
    (a : Annuli test.need K) :
    Sparse univ (a.record (occurrences S.M) (x ∘ g) i) q
      (test.price test.need (Budget.levels S.n)) := by
  let T := S.inUnits (x (g i)) one_pos
  refine test.cover (S:=T) le_rfl
    (a:=fun t => a.lo t/2) (z:=fun t => 2*a.hi t) ?_ ?_ ?_ ?_
  · intro t
    linarith only [a.lo_pos t]
  · intro t
    linarith only [a.valid t,a.lo_pos t]
  · intro t u lt
    linarith only [a.gaps lt,mul_lt_mul_of_pos_right gap ((a.lo_pos t).trans_le (a.valid t))]
  · intro u v z t
    obtain ⟨j,hj,h,k⟩ := z.2 t
    have m := Sample.hit (S:=S) hj
    have ne : g j ≠ g i := by
      intro eq
      change a.lo t ≤ dist (x (g j)) (x (g i)) at h
      rw [eq,dist_self] at h
      exact (a.lo_pos t).not_ge h
    refine ⟨j,⟨m.mem,m.left,m.right,m.ne⟩,?_⟩
    intro w e
    have jmem := m.mem_of e
    obtain ⟨b,c⟩ := G.foot_outer m.mem hi rfl ne rfl rfl (spread j m.mem w jmem)
    change dist (x (g j)) (x (g i)) ≤ a.hi t at k
    change a.lo t ≤ dist (x (g j)) (x (g i)) at h
    rw [Set.mem_Icc,Sample.shift]
    exact ⟨(div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans b,
      c.trans (mul_le_mul_of_nonneg_left k (by norm_num))⟩

theorem early {S : Sample E} {x : Finset S.label → E} {g : Finset S.label → Finset S.label}
    (f : Frame E) (components : LiftedSlice.Uniform E q N)
    (spread : ∀ i ∈ S.M, ∀ y ∈ i, dist (S.Q i y) (x i) ≤ S.d i)
    (G : Grouping.Class S.M x (fun i => 100*S.d i) g) {i : Finset S.label} (hi : i ∈ S.M)
    (a : Annuli (LiftedSlice.length q N) 10) :
    Sparse univ (a.record (occurrences S.M) (x ∘ g) i) q
      (LiftedSlice.cost (LiftedSlice.length q N)) :=
  early_with (LiftedSlice.moving f components) (by norm_num) spread G hi a

theorem solve [ProperSpace E] (f : Frame E) (components : LiftedSlice.Uniform E q N)
    (next : Solved Positioned q (E:=E)) : Solved Ready q (E:=E) := by
  refine next.spatial (F:=E) (by norm_num : (0:ℝ) < 10)
    (LiftedSlice.length q N) (LiftedSlice.cost (LiftedSlice.length q N)) ?_
  intro S s
  obtain ⟨x,g,spread,G⟩ := s
  refine ⟨x ∘ g,?_,fun i _ => terminal spread G i⟩
  intro i hi a
  exact (early f components spread G hi a).grow (Nat.le_mul_of_pos_right _ (levels_pos S.n))

end Positions

theorem position_stage [ProperSpace E] (f : Frame E) (components : LiftedSlice.Uniform E q N)
    (next : Solved Positioned q (E:=E)) : Solved (E:=E) (fun _ => True) q := by
  refine Solved.group_with (F:=E) ?_ (Positions.solve f components next)
  intro S _
  obtain ⟨i,p⟩ := S.choose_role 0
  let x := fun j => S.Q j (i j)
  refine ⟨x,fun j => 100*S.d j,fun _ hj =>
    mul_pos (by norm_num) (S.s.mark _ hj).pos,?_⟩
  intro c u _ g G
  refine ⟨x,g,?_,G⟩
  intro j hj y hy
  have m := (S.inside (f:=c) (i:=u) (j:=j)).mp hj |>.1
  exact (S.s.mark j m).spread _ hy _ (p j m).1

theorem tests_of_positioned [ProperSpace E] (f : Frame E)
    (components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N)
    (next : ∀ q : ℕ, 0 < q → Solved Positioned q (E:=E)) : Tests E := by
  apply Solved.to_tests
  intro q pos
  obtain ⟨N,c⟩ := components q pos
  exact position_stage f c (next q pos)

end Voronoi.Exponent.Nearest
