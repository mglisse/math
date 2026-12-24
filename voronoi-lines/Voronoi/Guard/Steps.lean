import Voronoi.Guard.Height

/-!
# One direction test, with isolation only across different steps
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem across_test {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) : Test (χ:=χ) (4*K) γ ρ (Cluster A H γ) Λ := by
  obtain ⟨R,b,f,slow,test⟩ := chart_test p V pv pz
  refine ⟨max 1 R,b+2,f,slow,?_⟩
  intro q S h D sep
  by_cases ne : ∃ x y, D.record x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨U,sub,full,base,W,⟨u,inc,sub'⟩,r⟩ := reserve_subseries (δ:=201) h.sm.1 D (le_refl (b+2)) (by
    intro i hi j _ t
    have d := mul_le_mul_of_nonneg_right (le_max_left 1 R) (S.positive_d i hi).le
    linarith only [t,d]) ne (fun _ _ g => g) (fun _ _ => True) (fun _ _ _ _ _ => .inl trivial)
  have z := h.sub sub
  have c := p.chart z.toWindow full base
  have t := test q _ ⟨z,c⟩ (W.take (Nat.le_succ _) (le_max_right _ _))
    ((sep.sub (Z:=W) _ inc sub').take _ _)
  exact t.mono fun _ _ g => (r g).take _ _

theorem diameter_test {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) : Test (χ:=χ) (4*K) γ ρ (Nearby.Window A H) Λ := by
  have large := large_foot_test_cost V pv p.pg (by linarith only [p.short,p.low])
  refine ((across_test p V pv pz).either (Test.free large)).partition 2 ?_
  intro S w
  let f := fun i => decide (∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i)
  refine ⟨Bool,f,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨w.sub sub,fun _ hj => of_decide_eq_true ((eq _ hj).trans z)⟩
  · refine .inr ⟨w.sm.1.sub sub,?_⟩
    intro j hj x hx
    exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true ⟨x,hx,e⟩)))).le

end
end Voronoi.Guard
