import Voronoi.Flip.Observe

/-!
# All the estimates at strict ties persist under one perturbation
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

variable {L : ι → Site R3} {d : Fin n → ℝ}

theorem View.stable [Fintype ι] (g : View f L i j ε A H B X) :
    ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 (L,X), View f z.1 i j ε A H B z.2 := by
  let R (z : (ι → Site R3) × R3) := (z.1 i).residual z.2
  let b z := ‖‖R z‖⁻¹ • R z - f.N‖
  let J := (L,X)
  obtain ⟨p,⟨l,u⟩,x,y,c,h,s,w⟩ := g
  have ct (k) : ContinuousAt (fun z : (ι → Site R3) × R3 => (z.1 k).foot z.2) J := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have cr : ContinuousAt R J := continuousAt_snd.sub (ct i)
  have cb : ContinuousAt b J :=
    (((cr.norm.inv₀ p.ne').smul cr).sub continuousAt_const).norm
  have du : ContinuousAt (fun z : (ι → Site R3) × R3 => ‖(z.1 i).u - (z.1 j).u‖) J := by
    fun_prop
  have win : ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 J,
      ∀ k, k ≠ i → k ≠ j → (z.1 k).score z.2 < (z.1 i).score z.2 := by
    have cs (k) : ContinuousAt (fun z : (ι → Site R3) × R3 => (z.1 k).score z.2) J := by
      unfold Site.score Site.station
      fun_prop
    refine eventually_all.mpr fun k => ?_
    by_cases v : k ≠ i ∧ k ≠ j
    · exact ((cs k).eventually_lt (cs i) (w k v.1 v.2)).mono fun _ e _ _ => e
    · exact Eventually.of_forall fun _ p q => (v ⟨p,q⟩).elim
  have size := cr.norm.eventually_const_lt p
  have slope := (cb.eventually_const_lt l).and (cb.eventually_lt_const u)
  have near := (ct i).norm.eventually_lt_const x
  have small := (cr.norm.mul cb).eventually_lt_const y
  have chord := ((ct j).sub (ct i)).norm.eventually_lt
    ((continuousAt_const.mul cr.norm).mul continuousAt_const) c
  have travel := ((continuousAt_const.mul cr.norm).mul (cb.pow 2)).eventually_const_lt h
  have motion := ((ct i).norm.mul du).eventually_lt
    (continuousAt_const.mul (cr.norm.mul cb)) s
  exact size.and (slope.and (near.and (small.and (chord.and (travel.and (motion.and win))))))

def Visit (f : Frame R3) (L : ι → Site R3) (i j : ι) (ε A H B : ℝ) :=
  ∃ X, View f L i j ε A H B X ∧ (L i).score X = (L j).score X

theorem Visit.stable [Fintype ι] (g : Visit f L i j ε A H B)
    (dl : Arbitrary.Distinct L) (ne : i ≠ j) :
    ∀ᶠ S in 𝓝 L, Visit f S i j ε A H B := by
  obtain ⟨X,p,t⟩ := g
  exact Departure.straddle dl ne t p.stable

theorem perturb [Fintype ι] [LinearOrder ι]
    (dl : Arbitrary.Distinct L) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (v : ∀ e ∈ E, ∀ k, Visit f L e.1 e.2 ε A H (d k)) :
    ∃ S : ι → Site R3, Nearest.Skew S ∧
      ∀ e ∈ E, ∀ k, Visit f S e.1 e.2 ε A H (d k) := by
  have keep : ∀ᶠ S in 𝓝 L, ∀ e ∈ E, ∀ k, Visit f S e.1 e.2 ε A H (d k) :=
    E.eventually_all.mpr fun e h => eventually_all.mpr fun k =>
      (v e h k).stable dl (ne e h)
  obtain ⟨S,u,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ keep
  exact ⟨S,(show Nearest.Generic S from g).skew,u⟩

end
end Voronoi.Flip
