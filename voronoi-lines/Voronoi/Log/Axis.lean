import Voronoi.Log.Resources

/-!
# Height or diameter order near the axis
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D j l : ℕ}
variable {γ : ℝ}

theorem near_height (P : Angle.Family R3) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (tiny : c ≤ 1/100) (cut : 100*20100*γ ≤ 1)
    (next : Feasible (fun _ => HeightBand C H c γ)) :
    Feasible (fun _ S => ByAxis C H c S ∧ SomeSmall S γ) := by
  let p := P.atQ 0
  let K := max 20100 (2080*(3*C^2)^2/p.δ^2)
  have enough : 2080*(3*C^2)^2 ≤ p.δ^2*K :=
    (div_le_iff₀' (pow_pos p.pos 2)).mp (le_max_right _ _)
  obtain ⟨k,pk,step⟩ := Flags.length_exists p (by norm_num : (1:ℝ) < 9)
  let n := (motion 0).need
  let m := P.b*k
  refine next.bands K (Flags.count n m) (flag_cost P n m) ?_
  rintro q S ⟨⟨sm,N,a,near⟩,foot⟩
  have t := ByAxis.data (P.atQ q) a big sm large hcap
    near tiny foot cut (le_max_left _ _) enough
  exact ⟨S.Z N,fun _ hi => a.alt hi,fun A =>
    (Flags.cover_with A t (motion q) le_rfl pk le_rfl step).mono (fun _ _ h => ⟨trivial,h⟩),
    fun _ sub band => represents ⟨sm.sub sub,foot.sub sub,N,a.sub sub,near.sub sub,band⟩⟩

theorem near_diameter (pos : 0 < γ) (g : γ ≤ 201)
    (next : Feasible (fun _ => DiameterBand C H)) :
    Feasible (fun _ S => ByAxis C H c S ∧ AllLarge γ S) := by
  refine next.bands (201/γ) (motion 0).need (motion_cost (motion 0).need) ?_
  rintro q S ⟨⟨sm,N,a,_⟩,large⟩
  refine ⟨S.d,S.positive_d,?_,fun _ sub band =>
    represents ⟨⟨sm.sub sub,N,a.sub sub⟩,band⟩⟩
  intro A
  refine (A.progress_with (motion q) le_rfl pos (by norm_num : (0:ℝ) < 201) g
    (by rw [one_mul,mul_div_cancel₀ _ pos.ne']) ?_).grow (Nat.le_mul_of_pos_right _ (Budget.levels_pos _))
  intro x y g t
  obtain ⟨i,hi,m⟩ := g t
  exact ⟨i,hi,m,fun _ e => ⟨large _ m.mem _ (m.mem_of e),sm.1 _ m.mem _ (m.mem_of e)⟩⟩

theorem near_axis (P : Angle.Family R3) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (tiny : c ≤ 1/100) (pos : 0 < γ) (cut : 100*20100*γ ≤ 1)
    (diam : Feasible (fun _ => DiameterBand C H)) (ht : Feasible (fun _ => HeightBand C H c γ)) :
    Feasible (fun _ => ByAxis C H c) := by
  have one := near_height P big large hcap tiny cut ht
  have two := near_diameter (c:=c) pos (by linarith only [cut]) diam
  refine one.dichotomy two ?_
  rintro _ S ⟨sm,N,a,near⟩
  let P := fun i => ∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i
  let f := fun i => decide (P i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  have v : ByAxis C H c (S.piece f i) :=
    ⟨sm.sub sub,N,a.sub sub,near.sub sub⟩
  by_cases z : P i
  · exact .inl ⟨v,fun j hj => of_decide_eq_true ((eq j hj).trans (decide_eq_true z))⟩
  · refine .inr ⟨v,?_⟩
    intro j hj x hx
    have w : ¬ P j := of_decide_eq_false ((eq j hj).trans (decide_eq_false z))
    exact (lt_of_not_ge (fun e => w ⟨x,hx,e⟩)).le

end Voronoi.Log
