import Voronoi.Anchors.Angular

/-!
# One spatial order on the unit sphere
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

theorem Scene.annuli {f : ℕ → ℕ} (d : Scene δ ε H (view S i) S)
    (test : ∀ (T : Sample R3 χ) (N : R3), Scene δ ε H N T → Positive N T →
      ∀ A : Series T (β T N) b K, Sparse univ A.record q (f (levels T.n)))
    (w : Annuli b (8*max 1 K)) :
    Sparse univ (w.record (occurrences S.M) (view S) i) q (f (levels S.n)) := by
  let F := w.record (occurrences S.M) (view S) i
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  let N := view S i
  let D (t) := S.M.filter fun j => dist (view S j) N ∈ Set.Icc (w.lo t) (w.hi t)
  let U := S.M.filter fun j => 0 < β S N j
  have sub : U ⊆ S.M := filter_subset _ _
  have mem (t) (j) (h : j ∈ D t) : j ∈ U := by
    obtain ⟨m,a,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,(half_pos ((w.lo_pos t).trans_le a)).trans_le (d.angle m).1⟩
  obtain ⟨A,z⟩ := keep_series (z:=β S N) (K:=K) sub D ne (by
    intro x y g t
    obtain ⟨j,hj,e⟩ := g.2 t
    have m := Sample.hit (S:=S) hj
    have f : j ∈ D t := mem_filter.mpr ⟨m.mem,e⟩
    exact ⟨j,f,mem t j f,m⟩) (by
    intro t u lt j hj h l hl _
    obtain ⟨m,_,a⟩ := mem_filter.mp hj
    obtain ⟨o,b,_⟩ := mem_filter.mp hl
    have p : 0 < max (1:ℝ) K := lt_of_lt_of_le one_pos (le_max_left _ _)
    have z := (mul_le_mul_of_nonneg_right (le_max_right 1 K) (mem_filter.mp h).2.le)
    have f : β S N j ≤ 2*w.hi t := (d.angle m).2.trans (by linarith only [a])
    have e : β S N l ≥ w.lo u/2 := le_trans (by linarith only [b]) (d.angle o).1
    linarith only [z,mul_le_mul_of_nonneg_left f p.le,e,w.gaps lt,w.lo_pos u])
  exact (test _ _ (d.sub sub) (fun _ h => (mem_filter.mp h).2) A).mono fun _ _ g => z g

def Cap (δ ε H : ℝ) (S : Sample R3 χ) := Base ε H S ∧
  ∀ i ∈ S.M, ∀ j ∈ S.M, dist (view S i) (view S j) ≤ δ/2

theorem bearing (pd : 0 < δ) (cut : δ ≤ 1) (pe : ε ≤ 1) (big : 4 ≤ H)
    (test : Pass (χ:=χ) (Scene δ ε H))
    (done : Feasible (χ:=χ) 0 (fun _ => Along 201 H)) :
    Feasible (χ:=χ) 0 (fun _ S => Tiny ε S ∧ SmallDiameter H S) := by
  obtain ⟨K,b,f,slow,t⟩ := test
  have z : Feasible (χ:=χ) 0 (fun _ => Cap δ ε H) := by
    refine done.spatial (K:=8*max 1 K) (by positivity) b slow ?_
    rintro q S ⟨s,a⟩
    have d (i) (hi : i ∈ S.M) : Scene δ ε H (view S i) S :=
      ⟨s,s.unit hi,cut,fun j hj => a j hj i hi⟩
    refine ⟨view S,fun _ hi => (d _ hi).annuli (t q),?_⟩
    intro i hi
    have sub : (S.piece (view S) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    exact represents (((d _ hi).sub sub).same fun _ h => (mem_fiber.mp h).2)
  refine z.mesh 1 (half_pos pd) ?_
  rintro _ S ⟨u,v⟩
  have s : Base ε H S := ⟨u,v,pe,big⟩
  refine ⟨view S,fun _ h => (s.unit h).le,?_⟩
  intro U sub a
  refine represents ⟨s.sub sub,?_⟩
  intro i hi j hj
  rw [dist_eq_norm]
  exact (a i hi j hj).le

end
end Voronoi.Anchors
