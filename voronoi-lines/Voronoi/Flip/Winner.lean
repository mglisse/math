import Voronoi.Flip.Center

/-!
# The designated pair wins strictly against all the other lines
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

theorem Hit.away (h : Hit ε a b i j x w) (u : k ≠ i) (v : k ≠ j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w < |miss a b i j x w k s| := by
  apply durable (g:=fun _ => w) continuousAt_const (miss_cont _ _ _ _ _ _ _).continuousAt
  simp only [miss,above,along_zero,zero_mul,length_zero,div_one,mul_one]
  rcases lt_abs.mp (h.gap k u v) with e|e
  · exact lt_abs.mpr (.inr (by linarith only [e,h.pos]))
  · exact lt_abs.mpr (.inl (by linarith only [e,h.pos]))

theorem Hit.tie (h : Hit ε a b i j x w) (f : Frame R3) (B s : ℝ) :
    (lines f a b s i).score (center f a b i j x w B s) =
      (lines f a b s j).score (center f a b i j x w B s) := by
  let X := center f a b i j x w B s
  have E (k : ι) (m : k = i ∨ k = j) :
      ‖X‖^2 - 2*(lines f a b s k).score X = (s*w*alt B)^2+(s*w)^2 := by
    rw [← Site.distance]
    unfold X
    rw [h.observed _ _ _ m,up,smul_add,smul_smul,location]
  change (lines f a b s i).score X = (lines f a b s j).score X
  linarith only [E i (.inl rfl),E j (.inr rfl)]

theorem Hit.wins [Fintype ι] (h : Hit ε a b i j x w) (f : Frame R3) (B : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k, k ≠ i → k ≠ j →
      (lines f a b s k).score (center f a b i j x w B s) <
        (lines f a b s i).score (center f a b i j x w B s) := by
  refine eventually_all.mpr fun k => ?_
  by_cases u : k ≠ i ∧ k ≠ j
  · filter_upwards [self_mem_nhdsWithin,h.away u.1 u.2] with s ps p _ _
    change 0 < s at ps
    have q := (sq_lt_sq₀ h.pos.le (abs_nonneg _)).mpr p
    rw [sq_abs] at q
    have E (k : ι) := (lines f a b s k).distance (center f a b i j x w B s)
    simp_rw [measure,location] at E
    have F := E i
    rw [(h.hits s).1] at F
    linarith only [E k,F,mul_lt_mul_of_pos_left q (sq_pos_of_pos ps)]
  · exact Eventually.of_forall fun _ c d => (u ⟨c,d⟩).elim

theorem Hit.chord (h : Hit ε a b i j x w) (f : Frame R3) (B : ℝ) (ps : 0 < s) :
    ‖(lines f a b s j).foot (center f a b i j x w B s) -
      (lines f a b s i).foot (center f a b i j x w B s)‖ ≤ s*w*(s*|b i-b j|) := by
  let X := center f a b i j x w B s
  have eq : (lines f a b s j).foot X - (lines f a b s i).foot X =
      (lines f a b s i).residual X - (lines f a b s j).residual X := by
    unfold Site.residual
    abel
  rw [eq]
  unfold X
  rw [h.observed _ _ _ (.inl rfl),h.observed _ _ _ (.inr rfl),← smul_sub,up,up,
    add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos ps h.pos)]
  refine mul_le_mul_of_nonneg_left ((in_change _ _ _).trans ?_) (mul_pos ps h.pos).le
  rw [← mul_sub,abs_mul,abs_of_pos ps]

end
end Voronoi.Flip
