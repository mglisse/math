import Voronoi.Short.Flags
import Voronoi.Short.Repeated

/-!
# Either height or diameter controls the order near the axis
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

variable {γ : ℝ}

theorem height_test (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (tiny : c ≤ 1/100) (cut : 100*20100*γ ≤ 1) :
    ∃ (K : ℝ) (b : ℕ) (f : ℕ → ℕ), Slow f ∧
      ∀ q (S : Sample R3 χ) N, SmallDiameter H S → Axis S N C → CloseAxis S N c → SomeSmall S γ →
        ∀ A : Series S (S.Z N) b K, Sparse univ A.record q (f (levels S.n)) := by
  let p := P.atQ 0
  let K := max 20100 (2080*(3*C^2)^2/p.δ^2)
  have enough : 2080*(3*C^2)^2 ≤ p.δ^2*K :=
    (div_le_iff₀' (pow_pos p.pos 2)).mp (le_max_right _ _)
  obtain ⟨k,pk,step⟩ := Flags.length_exists p (by norm_num : (1:ℝ) < 9)
  let n := V.need
  let m := P.b*k
  refine ⟨K,2*Flags.count n m,_,flag_cost V P n m,?_⟩
  intro q S N sm a near foot A
  have t := ByAxis.data (P.atQ q) a big sm large hcap
    near tiny foot cut (le_max_left _ _) enough
  exact (flags V P A t (by norm_num) le_rfl pk le_rfl step).mono (fun _ _ h => ⟨trivial,h⟩)

theorem near_height (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (tiny : c ≤ 1/100) (cut : 100*20100*γ ≤ 1)
    (next : Feasible (χ:=χ) 0 (fun _ => HeightBand C H c γ)) :
    Feasible (χ:=χ) 0 (fun _ S => ByAxis C H c S ∧ SomeSmall S γ) := by
  obtain ⟨K,b,_,slow,t⟩ := height_test V P big large hcap tiny cut
  refine next.bands K b slow ?_
  rintro q S ⟨⟨sm,N,a,near⟩,foot⟩
  exact ⟨S.Z N,fun _ hi => a.alt hi,t q S N sm a near foot,
    fun _ sub band => represents ⟨sm.sub sub,foot.sub sub,N,a.sub sub,near.sub sub,band⟩⟩

theorem large_foot_test_cost {Λ : (ℕ → ℕ) → Prop} (V : Motion χ) (pv : Λ (V.price V.need)) (pos : 0 < γ) (g : γ ≤ 201) :
    Repeated (χ:=χ) (fun S => Positioned S ∧ AllLarge γ S) Λ := by
  refine ⟨100*201/γ,V.need,_,pv,?_⟩
  rintro q S ⟨sm,large⟩ A
  refine (A.progress_with (V.test q) le_rfl pos (by norm_num : (0:ℝ) < 201) g
    (by rw [mul_div_cancel₀ _ pos.ne']) ?_)
  intro x y g t
  obtain ⟨i,hi,m⟩ := g t
  exact ⟨i,hi,m,fun _ e => ⟨large _ m.mem _ (m.mem_of e),sm _ m.mem _ (m.mem_of e)⟩⟩

theorem large_foot_test (V : Motion χ) (pos : 0 < γ) (g : γ ≤ 201) :
    Repeated (χ:=χ) (fun S => Positioned S ∧ AllLarge γ S) := 
  large_foot_test_cost V (V.slow _) pos g

theorem near_diameter (V : Motion χ) (pos : 0 < γ) (g : γ ≤ 201)
    (next : Feasible (χ:=χ) 0 (fun _ => DiameterBand C H)) :
    Feasible (χ:=χ) 0 (fun _ S => ByAxis C H c S ∧ AllLarge γ S) := by
  have t := (large_foot_test V pos g).mono
    (P:=fun S => ByAxis C H c S ∧ AllLarge γ S) (fun _ w => ⟨w.1.1.1,w.2⟩)
  refine t.count (next.mono ?_) ?_
  · rintro _ _ ⟨⟨⟨sm,N,a,_⟩,_⟩,h⟩
    exact ⟨⟨sm,N,a⟩,h⟩
  · rintro _ ⟨⟨sm,N,a,near⟩,large⟩ _ h
    exact ⟨⟨sm.sub h,N,a.sub h,near.sub h⟩,fun _ hi => large _ (h hi)⟩

theorem near_axis (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (tiny : c ≤ 1/100) (pos : 0 < γ) (cut : 100*20100*γ ≤ 1)
    (diam : Feasible (χ:=χ) 0 (fun _ => DiameterBand C H)) (ht : Feasible (χ:=χ) 0 (fun _ => HeightBand C H c γ)) :
    Feasible (χ:=χ) 0 (fun _ => ByAxis C H c) := by
  have one := near_height V P big large hcap tiny cut ht
  have two := near_diameter (c:=c) V pos (by linarith only [cut]) diam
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

end
end Voronoi.Short
