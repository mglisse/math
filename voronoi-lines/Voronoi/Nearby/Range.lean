import Voronoi.Nearby.Reserve

/-!
# Comparable center distances in the presence of smaller configurations
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

def Tracked (A H γ ρ c : ℝ) (S : Sample R3 χ) :=
  Cluster A H γ S ∧ Tracks ρ (c/2) S

theorem Tracked.sub (t : Tracked A H γ ρ c S) (f : F ⊆ S.M) :
    Tracked A H γ ρ c (S.within F f) := ⟨t.1.sub f,t.2.sub f⟩

/-- Small projections at the selected marks give a common direction
without any constraint on the ratios of the diameters. -/
theorem Tracked.tight (t : Tracked A H γ ρ c S)
    (low : ∀ i ∈ S.M, ∃ x ∈ i,
      ‖S.Q i x‖ ≤ ρ*S.d i ∧ ∀ j ∈ S.M, ‖(S.L x).p‖ ≤ ρ*S.d j) : CloseViews c S := by
  have cmp (i) (hi : i ∈ S.M) (j) (hj : j ∈ S.M) (ord : ‖S.X i‖ ≤ ‖S.X j‖) :
      ‖view S i-view S j‖ ≤ c/2*(aperture S i+aperture S j) := by
    obtain ⟨x,hx,f,h⟩ := low _ hj
    exact t.2 i hi j hj (by linarith only [ord,norm_nonneg (S.X j)]) x hx (h _ hi) f
  intro i hi j hj
  rcases le_total ‖S.X i‖ ‖S.X j‖ with a|a
  · exact cmp i hi j hj a
  rw [norm_sub_rev,add_comm]
  exact cmp j hj i hi a

namespace Tuning
variable (p : Tuning P A H B K c M γ ρ)
include p

theorem band_close (t : Tracked A H γ ρ c S) (band : OneBand S.M (centerLength S)) :
    CloseViews c S := by
  obtain ⟨R,pr,d⟩ := band
  unfold centerLength at d
  have cmp (i) (hi : i ∈ S.M) (j) (hj : j ∈ S.M) (ord : S.d j ≤ S.d i) :
      ‖view S i-view S j‖ ≤ c/2*(aperture S i+aperture S j) := by
    obtain ⟨x,hx,f⟩ := t.1.foot _ hj
    have low := f.trans (mul_le_mul_of_nonneg_right p.short (S.positive_d _ hj).le)
    exact t.2 i hi j hj (by linarith only [(d _ hi).2,(d _ hj).1,pr]) x hx
      (((S.L x).sizes (S.X j)).1.trans (low.trans (mul_le_mul_of_nonneg_left ord p.pos.le))) low
  intro i hi j hj
  rcases le_total (S.d j) (S.d i) with a|a
  · exact cmp i hi j hj a
  rw [norm_sub_rev,add_comm]
  exact cmp j hj i hi a

/-- The factor four is harmless. There cannot be two nonempty
height blocks separated by more than four. -/
theorem single_range
    (leaf : Feasible (χ:=χ) 0 (fun _ => HeightBand (spanC B) H c γ)) :
    Feasible (χ:=χ) 0 (fun _ S => Tracked A H γ ρ c S ∧ OneBand S.M (centerLength S)) := by
  have empty : Feasible (χ:=χ) 0 (fun _ S => S.M = ∅) := by
    refine Feasible.single fun _ _ e _ h => ?_
    simp [e] at h
  have full : Feasible (χ:=χ) 0 (fun _ S => Tracked A H γ ρ c S ∧ OneBand S.M (centerLength S) ∧ S.M.Nonempty) := by
    refine leaf.bands 4 2 (Slow.const 1) ?_
    rintro q S ⟨t,band,ne⟩
    obtain ⟨N,z,near⟩ := p.axis t.1.toWindow ne (p.band_close t band)
    refine ⟨S.Z N,fun _ hi => z.alt hi,?_,fun _ h v =>
      represents ⟨t.1.sm.sub h,t.1.foot.sub h,N,z.sub h,near.sub h,v⟩⟩
    intro D
    obtain ⟨i,hi⟩ := D.full 0
    obtain ⟨j,hj⟩ := D.full 1
    have h := D.sub _ hi
    have g := D.sub _ hj
    obtain ⟨R,_,a⟩ := band
    unfold centerLength at a
    exfalso
    linarith only [(a i h).1,(a j g).2,level_hi t.1.toWindow p.big p.high z h,level_le z j,
      D.gaps (show (0:Fin 2) < 1 by decide) i hi j hj]
  refine (empty.either full).mono ?_
  rintro _ S ⟨t,h⟩
  rcases eq_empty_or_nonempty S.M with e|e
  · exact .inl e
  exact .inr ⟨t,h,e⟩

end Tuning

end
end Voronoi.Nearby
