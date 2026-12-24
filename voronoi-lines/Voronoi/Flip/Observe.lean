import Voronoi.Flip.Room

/-!
# Strict estimates for one repeated pair
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

/-- The extra direction test uses the gap of this pair alone. -/
def View (f : Frame R3) (L : ι → Site R3) (i j : ι) (ε A H B : ℝ) (X : R3) : Prop :=
  let q := (L i).foot X
  let r := ‖(L i).residual X‖
  let θ := ‖r⁻¹ • (L i).residual X - f.N‖
  0 < r ∧ θ ∈ Set.Ioo (1/(2*B)) (3/B) ∧ ‖q‖ < A ∧ r*θ < A ∧
  ‖(L j).foot X - q‖ < ε*r*H ∧ A*H < A^3*r*θ^2 ∧
  ‖q‖ * ‖(L i).u - (L j).u‖ < ε*(r*θ) ∧
  ∀ k, k ≠ i → k ≠ j → (L k).score X < (L i).score X

theorem Hit.station (h : Hit ε a b i j x w) (pe : 0 < ε) (f : Frame R3) (B : ℝ)
    (room : Room ε A B x w |b i-b j|) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
    let q := (lines f a b s i).foot (center f a b i j x w B s)
    ‖q‖ < A ∧ ‖q‖ * |b i-b j| < ε*w := by
  let q (s : ℝ) := center f a b i j x w B s - (s*w) • up f B (s*b i)
  have cq : Continuous q := by
    unfold q center pt above along up inward
    fun_prop (disch := intro z; exact (length_pos _).ne')
  have at0 : ‖q 0‖ = |x| := by
    simp [q,center,pt,norm_smul,f.norme]
  have size := (cq.norm.continuousAt (x:=0)).eventually_lt_const
    (show ‖q 0‖ < A by rw [at0]; exact room.here)
  have d : ‖q 0‖ * |b i-b j| < ε*w := by
    rw [at0,h.speed]
    linarith only [h.small,mul_pos pe h.pos]
  have shift := ((cq.norm.mul continuous_const).continuousAt (x:=0)).eventually_lt_const d
  filter_upwards [(size.and shift).filter_mono nhdsWithin_le_nhds] with s g
  have E : q s = (lines f a b s i).foot (center f a b i j x w B s) := by
    unfold q
    rw [← h.observed f B s (.inl rfl),Site.residual,sub_sub_cancel]
  rw [← E]
  exact g

theorem Hit.view [Fintype ι] (h : Hit ε a b i j x w) (pe : 0 < ε) (f : Frame R3)
    (bl : 1 ≤ B) (room : Room ε A B x w |b i-b j|) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      View f (lines f a b s) i j ε A (A*s) B (center f a b i j x w B s) := by
  filter_upwards [self_mem_nhdsWithin,room.caps bl 1,h.station pe f B room,h.wins f B]
    with s ps cap loc win
  change 0 < s at ps
  have b₀ : 0 < B := by linarith
  have p := mul_pos ps h.pos
  have eq := h.observed f B s (.inl rfl)
  have ang := angles p bl eq
  have E := residual_size p bl eq
  obtain ⟨step,short,gain,small,big⟩ := room.angles pe h.pos ps bl ang.1 ang.2 cap.2
  rw [← E] at small gain short big
  refine ⟨E.symm ▸ mul_pos p b₀,step,loc.1,small,(h.chord f B ps).trans_lt short,gain,?_,win⟩
  have d : ‖(lines f a b s i).u - (lines f a b s j).u‖ ≤ s * |b i-b j| := by
    refine (tan_change f _ _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos ps]
  refine (mul_le_mul_of_nonneg_left d (norm_nonneg _)).trans_lt
    (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left big pe.le))
  linarith only [mul_lt_mul_of_pos_left loc.2 ps]

end
end Voronoi.Flip
