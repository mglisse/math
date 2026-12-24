import Voronoi.Flip.Perturb

/-!
# Using one spatial window for all edges at all angles
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

variable [Fintype ι] {d : Fin n → ℝ}

theorem Hit.ready (h : Hit ε a b i j x w) (f : Frame R3)
    (pe : 0 < ε) (bl : 1 ≤ B) :
    ∀ᶠ A in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), Visit f (lines f a b s) i j ε A (A*s) B := by
  filter_upwards [eventually_room pe x |b i-b j| B h.pos] with A r
  exact (h.view pe f bl r).mono fun s g => ⟨_,g,h.tie f _ _⟩

theorem Pattern.window (g : Pattern ε m ι) (f : Frame R3) (pe : 0 < ε)
    (bl : ∀ k, 1 ≤ d k) :
    ∃ A : ℝ, 1 < A ∧ ∀ M : ℝ, ∃ (H : ℝ) (L : ι → Site R3), 0 < H ∧
      (∀ k, M*H < 1/(2*d k)) ∧ Nearest.Skew L ∧
      ∀ e ∈ g.E, ∀ k, Visit f L e.1 e.2 ε A H (d k) := by
  have v : ∀ᶠ A in atTop, ∀ e ∈ g.E, ∀ k, ∀ᶠ s in 𝓝[>] (0:ℝ),
      Visit f (lines f g.a g.b s) e.1 e.2 ε A (A*s) (d k) := by
    refine g.E.eventually_all.mpr fun e h => eventually_all.mpr fun k => ?_
    obtain ⟨x,w,hit⟩ := g.hit e h
    exact hit.ready f pe (bl k)
  obtain ⟨A,p,u⟩ := ((eventually_gt_atTop 1).and v).exists
  refine ⟨A,p,fun M => ?_⟩
  have pv : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ e ∈ g.E, ∀ k,
      Visit f (lines f g.a g.b s) e.1 e.2 ε A (A*s) (d k) :=
    g.E.eventually_all.mpr fun e h => eventually_all.mpr (u e h)
  have cap : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k, M*(A*s) < 1/(2*d k) := by
    refine eventually_all.mpr fun k => ?_
    have b : 0 < d k := by linarith only [bl k]
    exact ((show ContinuousAt (fun s => M*(A*s)) (0:ℝ) by fun_prop).eventually_lt_const
      (show M*(A*0) < 1/(2*d k) by rw [mul_zero,mul_zero]; positivity)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨s,⟨vis,c⟩,ps⟩ := ((pv.and cap).and self_mem_nhdsWithin).exists
  change 0 < s at ps
  have ne (e) (m : e ∈ g.E) : e.1 ≠ e.2 := by
    obtain ⟨_,_,h⟩ := g.hit e m
    exact fun eq => (ne_of_lt h.rise) (congrArg g.a eq)
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨L,sk,w⟩ := perturb (distinct _ g.b g.inject ps) ne vis
  exact ⟨A*s,L,mul_pos (by linarith) ps,c,sk,w⟩

end
end Voronoi.Flip
