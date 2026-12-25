import Voronoi.SmallTurns.Backwards

/-!
# A constant test when both contacts stay close to the anchor
-/

namespace Voronoi.SmallTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

def Test (d : ℕ) (K μ H : ℝ) (b J : ℕ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β} {n L}
    {T : Table S Z n} {Y : Z → R3} {G : ℝ}, b ≤ n → H ≤ G →
      Fan T V E L Y K G → (∀ e ∈ E, ∀ i, Small T Y e i μ) → ThinAt V E (J*L)

theorem graph (d : ℕ) (big : 100 ≤ K) :
    ∃ μ H b J, 0 < μ ∧ μ ≤ 1/4 ∧ 0 < b ∧ Test d K μ H b J := by
  obtain ⟨c₀,pc₀,f⟩ := AngularRows.pivot
  let c := min 1 c₀
  have pc := lt_min (zero_lt_one : (0:ℝ) < 1) pc₀
  have pk : 0 < K := by linarith only [big]
  let μ := c/(2*K)
  have pm : 0 < μ := div_pos pc (by positivity)
  have sm : μ ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    (by linarith only [big,show c ≤ 1 from min_le_left _ _])
  obtain ⟨A,pa,k⟩ := f c pc (min_le_right _ _)
  obtain ⟨b,J,pb,v⟩ := k d
  let H := max (3/μ) (max (A*K^2) (max (K/c) (2*K^2/c)))
  refine ⟨μ,H,b+3,J,pm,sm,by omega,?_⟩
  intro S Z β E V n L T Y G length high p q
  simp only [H,max_le_iff] at high
  have sizes : Sizes K G μ A c := by
    refine ⟨zero_lt_one.trans_le pa,?_,?_,high.2.1,?_,?_⟩
    · have h : μ*(2*K) = c := div_mul_cancel₀ _ (by positivity)
      linarith only [h]
    · rw [mul_comm]
      exact (div_le_iff₀ pm).mp high.1
    · rw [mul_comm]
      exact (div_le_iff₀ pc).mp high.2.2.1
    rw [mul_comm c]
    exact (div_le_iff₀ pc).mp high.2.2.2
  obtain ⟨Q,h⟩ := backwards p sizes q length
  exact v le_rfl le_rfl h

end
end Voronoi.SmallTurns
