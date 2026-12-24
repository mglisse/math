import Voronoi.Short.Normals

/-!
# The two width groupings are the only whole logarithms
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ} [Geometry χ]
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

variable {U₀ : (ℕ → ℕ) → Prop}

theorem large_diameter_cost [Costs U₀] (V : Motion χ) (pv : U₀ (V.price V.need))
    (big : 1 ≤ C) : Feasible (χ:=χ) 0 (fun _ => LargeDiameter C) U₀ := by
  have one : Feasible (χ:=χ) 0 (fun _ => LargeDiameter.Close C) U₀ := by
    refine (bounded_terminal (χ:=χ) big U₀).bands 80400 (2*V.need) pv ?_
    intro q S s
    refine ⟨S.d,S.positive_d,?_,fun U h w =>
      represents (show BoundedBand C (S.within U h) from ⟨s.1.sub h,w⟩)⟩
    intro a
    refine a.advancing_with (V.test q) le_rfl (c:=1/4) (C:=201)
      (by norm_num) (by norm_num) (by norm_num) s.1.1 ?_
    intro i hi j hj gap
    exact LargeDiameter.advance s i hi j hj (by linarith only [gap,S.positive_d i hi])
  refine one.mesh (C+201) (by norm_num : (0:ℝ) < 1/16) ?_
  intro _ S s
  exact ⟨LargeDiameter.view S,s.bounded,fun _ h near => represents ⟨s.sub h,near⟩⟩

theorem large_diameter (V : Motion χ) (big : 1 ≤ C) :
    Feasible (χ:=χ) 0 (fun _ => LargeDiameter C) :=
  large_diameter_cost V (V.slow _) big

theorem cutoff_cost [Costs U₀] {T : Sample R3 χ → Prop} (V : Motion χ)
    (pv : U₀ (V.price V.need)) (big : 1 ≤ C)
    (small : Feasible (χ:=χ) a (fun _ S => T S ∧ SmallDiameter C S) U₀)
    (hered : ∀ S U h, T S → T (S.within U h)) :
    Feasible (χ:=χ) a (fun _ S => T S ∧ Positioned S) U₀ := by
  refine ((large_diameter_cost V pv big).grow (Nat.zero_le a)).dichotomy small ?_
  rintro _ S ⟨t,s⟩
  let c := fun i => decide (S.r i ≤ C*S.d i)
  refine ⟨c,?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases a : S.r i ≤ C*S.d i
  · refine .inl ⟨s.sub sub,?_⟩
    intro j hj
    have e : c j = c i := (S.inside (f:=c) (i:=i) (j:=j)).mp hj |>.2
    exact of_decide_eq_true (e.trans (decide_eq_true a))
  · refine .inr ⟨hered S _ sub t,s.sub sub,?_⟩
    intro j hj
    have e : c j = c i := (S.inside (f:=c) (i:=i) (j:=j)).mp hj |>.2
    exact lt_of_not_ge (of_decide_eq_false (e.trans (decide_eq_false a)))

theorem cutoff_with {T : Sample R3 χ → Prop} (V : Motion χ) (big : 1 ≤ C)
    (small : Feasible (χ:=χ) a (fun _ S => T S ∧ SmallDiameter C S))
    (hered : ∀ S U h, T S → T (S.within U h)) :
    Feasible (χ:=χ) a (fun _ S => T S ∧ Positioned S) :=
  cutoff_cost V (V.slow _) big small hered

theorem cutoff (V : Motion χ) (big : 1 ≤ C) (small : Feasible (χ:=χ) 1 (fun _ => SmallDiameter C)) :
    Feasible (χ:=χ) 1 (fun _ => Positioned) := by
  exact (cutoff_with (T:=fun _ => True) V big (small.mono fun _ _ h => h.2)
    (fun _ _ _ _ => trivial)).mono fun _ _ h => ⟨trivial,h⟩

theorem positioned (V : Motion χ) (P : Angles χ) : Feasible (χ:=χ) 1 (fun _ => Positioned) := by
  let p := P.atQ 0
  obtain ⟨H₀,s⟩ := orders V P (C:=2*p.width+403) (by linarith only [p.large_width])
  let H := max H₀ (2*(2*p.width+202))
  have cap : 2*(2*p.width+202) ≤ H := le_max_right _ _
  exact cutoff V (C:=H) (by linarith only [cap,p.large_width])
    (normal_stage P cap (s H (le_max_left _ _)))

theorem positions (V : Motion χ) (P : Angles χ) : Feasible (χ:=χ) 1 (fun _ => Positions.Ready) := by
  refine (positioned V P).spatial (by norm_num : (0:ℝ) < 1000) V.need (V.slow V.need) ?_
  intro q S s
  obtain ⟨x,g,spread,G⟩ := s
  refine ⟨x ∘ g,?_,fun i _ => Positions.terminal spread G i⟩
  intro i hi a
  exact Positions.early_with (V.test q) (by norm_num) spread G hi a

theorem all_samples (V : Motion χ) (P : Angles χ) : Feasible (χ:=χ) 2 (fun _ _ => True) := by
  refine (positions V P).group ?_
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

end
end Voronoi.Short
