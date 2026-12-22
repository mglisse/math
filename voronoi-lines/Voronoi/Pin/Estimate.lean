import Voronoi.Pin.Ranges

/-!
# Combining all angle scales
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem count_patch (V : Motion) (P : Angles) (p : 0 < τ) (lo : 8 ≤ K) (hi : 4 ≤ τ*K)
    (z : Settings (τ/K) ρ c) (size : K*κ ≤ 1) (small : 402*(K*κ) ≤ (P.atQ 0).δ*c) :
    Guard.Bound (χ:=none) (InPatch τ κ) := by
  have oriented : Guard.Bound (χ:=none) (fun S => ∃ N, Tight (τ/K) ((P.atQ 0).δ*c) (orient S N)) := by
    obtain ⟨f,s,h⟩ := tight V P z
    exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
  refine (Guard.Bound.of_feasible (Guard.wide_count V P 201)).split oriented ?_
  rintro S ⟨a,pa,l,N,n,h⟩
  let f := fun i => decide (S.r i ≤ 201*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp m).2
  by_cases z : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((eq _ m).trans z))
  refine .inr (patch_cone p lo hi size small ⟨a,pa,l,N,n,fun _ m => h _ (sub m)⟩ ?_)
  exact fun _ m => lt_of_not_ge (fun e => z ((eq _ m).symm.trans (decide_eq_true e)))

theorem all_ranges (V : Motion) (P : Angles) (p : 0 < τ) : Guard.Bound (χ:=none) (Good τ) := by
  let K := max 8 (4/τ)
  have lo : 8 ≤ K := le_max_left _ _
  have hi : 4 ≤ τ*K := by
    rw [mul_comm,← div_le_iff₀ p]; exact le_max_right _ _
  have pk : 0 < K := by linarith only [lo]
  obtain ⟨ρ,c,z⟩ := settings (div_pos p pk)
  let κ := min 1 ((P.atQ 0).δ*c/402)/K
  have d := (P.atQ 0).pos
  have pc := z.pc
  have l : 0 < κ := by unfold κ; positivity
  have e : K*κ = min 1 ((P.atQ 0).δ*c/402) := mul_div_cancel₀ _ pk.ne'
  have u : K*κ ≤ 1 := e.le.trans (min_le_left _ _)
  have v : 402*(K*κ) ≤ (P.atQ 0).δ*c := by
    linarith only [e.le.trans (min_le_right _ _)]
  exact sum_caps V P p l (count_patch V P p lo hi z u v)

end
end Voronoi.Pin
