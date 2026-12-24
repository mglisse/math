import Voronoi.Guard.Parts

/-!
# An order by height for the marks with a small contact
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem near_test {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) (pd : 0 < δ) (tiny : δ ≤ 1/100) (low : 4*δ ≤ ρ) :
    Test (χ:=χ) (4*K) γ ρ (fun S => Cluster A H γ S ∧ ByAxis (spanC B) H δ S) Λ := by
  obtain ⟨b,f,s,t⟩ := p.height_cost V pv pz
  refine ⟨max (max (4*K) (1/ρ)) (100000/ρ),b,f,s,?_⟩
  rintro q S ⟨w,sm,N,z,a⟩ D sep
  have grow (u v) (lt : u < v) (i) (hi : i ∈ D.part u) (j) (hj : j ∈ D.part v) :
      K*S.Z N i < S.Z N j := by
    have d := D.gaps lt i hi j hj
    have f := (S.positive_d i (D.sub _ hi)).le
    refine p.pair_growth w z a pd tiny low (D.sub _ hi) (D.sub _ hj) ?_
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) f) d)
    rintro ⟨one,two,three,four⟩
    refine sep _ _ lt i hi j hj ⟨⟨w.good i (D.sub _ hi),w.good j (D.sub _ hj),
      one,two,three,four⟩,?_,w.foot _ (D.sub _ hj)⟩
    have e := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) f) d
    rw [div_mul_eq_mul_div] at e
    exact (div_le_iff₀' p.pos).mp e.le
  let W : Series S (S.Z N) b K := ⟨D.part,D.sub,D.full,fun _ _ lt => grow _ _ lt⟩
  exact t q S sm w.foot N δ z a tiny W

theorem chart_test {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) :
    Test (χ:=χ) (4*K) γ ρ (fun S => Cluster A H γ S ∧ Along (spanC B) H S) Λ := by
  let δ := min (1/100) (ρ/4)
  have pd : 0 < δ := by have h := p.pos; unfold δ; positivity
  have tiny : δ ≤ 1/100 := min_le_left _ _
  have low : 4*δ ≤ ρ := by linarith only [show δ ≤ ρ/4 from min_le_right _ _]
  have yes := near_test p V pv pz pd tiny low
  have no := away_test_cost V P pv pz p.big p.wide p.cap pd tiny
  refine (yes.either (Test.free no)).partition 2 ?_
  rintro S ⟨w,sm,N,a⟩
  let f := fun i => decide (‖S.W N i‖ ≤ δ*S.d i)
  refine ⟨Bool,f,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨w.sub sub,sm.sub sub,N,a.sub sub,fun _ hj =>
      of_decide_eq_true ((eq _ hj).trans z)⟩
  refine .inr ⟨sm.sub sub,N,a.sub sub,?_⟩
  intro j hj
  exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true e)))).le

end
end Voronoi.Guard
