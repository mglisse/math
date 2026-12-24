import Voronoi.Flip.Window

/-!
# Arbitrarily many prescribed gaps between the angular windows
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

theorem bands (n : ℕ) (pe : 0 < ε) (sm : ε ≤ 1) (big : 2 ≤ K) :
    ∃ d : Fin n → ℝ, (∀ k, 1 ≤ d k) ∧ (∀ k, 3 / d k ≤ ε) ∧
      ∀ ⦃k j⦄, k < j → K*(3 / d k) ≤ 1/(2*d j) := by
  let d (k : Fin n) := 8/ε*(8*K)^(n-k.val)
  have p : 0 < 8/ε := by positivity
  have b : 1 ≤ 8*K := by linarith
  have gt (k : Fin n) : 8/ε ≤ d k :=
    le_mul_of_one_le_right p.le (one_le_pow₀ b)
  refine ⟨d,fun k => le_trans ?_ (gt k),fun k => ?_,fun k j lt => ?_⟩
  · rw [le_div_iff₀ pe]
    linarith
  · rw [div_le_iff₀ (p.trans_le (gt k))]
    have g := (div_le_iff₀' pe).mp (gt k)
    linarith
  · have g : d j * (8*K) ≤ d k := by
      unfold d
      rw [mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (by omega)) p.le
    rw [← mul_div_assoc,div_le_div_iff₀ (p.trans_le (gt k))
      (mul_pos (by norm_num) (p.trans_le (gt j)))]
    linarith only [g,mul_pos (show 0 < K by linarith) (p.trans_le (gt j))]

theorem Pattern.oriented [Fintype ι] (g : Pattern ε m ι) (e) (h : e ∈ g.E) :
    e.1 ≠ e.2 ∧ (e.2,e.1) ∉ g.E := by
  obtain ⟨_,_,u⟩ := g.hit e h
  refine ⟨fun eq => (ne_of_lt u.rise) (congrArg g.a eq),fun h' => ?_⟩
  obtain ⟨_,_,v⟩ := g.hit _ h'
  exact u.rise.not_ge v.rise.le

end
end Voronoi.Flip
