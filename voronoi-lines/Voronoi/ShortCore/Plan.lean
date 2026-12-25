import Voronoi.SlabWalk.Result

/-!
# Parameters for all tables in the short chord regime
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

structure Plan (d : ℕ) (η G : ℝ) where
  step : 0 < η
  small : η ≤ 1
  gap : 1 ≤ η*G
  grow : 2 ≤ G
  steps : ℕ → ℕ
  cost : ℕ → ℕ
  pos : ∀ h, 0 < steps h
  poly : Rate .height 0 steps
  single : Rate .height 1 cost
  test : ∀ {S : Sample R3 (some d)} {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z}
    {L n h : ℕ} {K : ℝ} {T : Table S Z n}, Sized S Z h → G ≤ K → steps h ≤ n →
      Valid T V E L K → Short T E η → ThinAt V E ((L+1)^2 * cost h)

theorem plans :
    ∃ η G : ℝ, ∀ d : ℕ, Nonempty (Plan d η G) := by
  obtain ⟨c₀,pc,p⟩ := LocalTilt.graph
  let c := min c₀ (1/2)
  have hc : 0 < c := lt_min pc (by norm_num)
  let η := c^2/100
  have g : Scale c η :=
    ⟨hc,min_le_right _ _,div_pos (pow_pos hc _) (by norm_num),by unfold η; linarith⟩
  obtain ⟨G,_,test⟩ := p c hc (min_le_left _ _)
  let K := max G (max 2 (1/η))
  have gap : 1 ≤ η*K := by
    rw [mul_comm]
    exact (div_le_iff₀ g.step).mp ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨k,⟨A⟩⟩ := LocalTilt.net g.step
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  refine ⟨η,K,?_⟩
  intro d
  obtain ⟨b,J,_,t⟩ := test d
  refine ⟨⟨g.step,g.small,gap,(le_max_left _ _).trans (le_max_right _ _),
    SlabWalk.need d m k b,SlabWalk.fee d m k b J,fun _ => by unfold SlabWalk.need; omega,
    SlabWalk.need_rate ..,SlabWalk.fee_rate ..,?_⟩⟩
  intro S Z β _ V E L n h k' T size high many q short
  exact SlabWalk.short size paths q g (gap.trans (mul_le_mul_of_nonneg_left high g.step.le))
    short A t ((le_max_left _ _).trans high) many

end
end Voronoi.ShortCore
