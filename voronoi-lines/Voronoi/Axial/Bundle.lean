import Voronoi.Axial.Tilt
import Voronoi.Exponent.Similarity

/-!
# Choosing an origin and an axis for a small bundle of lines
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {W : Finset (Site R3)}

/-- The point can be arbitrarily far along any of the lines. -/
def Near (W : Finset (Site R3)) (Q : R3) (D : ℝ) :=
  ∀ i ∈ W, ‖i.residual Q‖ ≤ D

theorem Near.mono (h : Near W Q D) (le : D ≤ H) : Near W Q H :=
  fun i hi => (h i hi).trans le

structure Bundle (W : Finset (Site R3)) (g : Frame R3) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  axis : ∃ i ∈ W, i.u = g.e
  max : ∃ j ∈ W, ‖j.u-g.e‖ = η
  near : ∀ i ∈ W, ‖i.u-g.e‖ ≤ η

theorem make_bundle (f : Frame R3)
    (hi : i ∈ W) (hj : j ∈ W) (diff : i.u ≠ j.u)
    (pd : 0 < δ) (small : δ ≤ tol) (cap : ∀ k ∈ W, ‖k.u-f.e‖ ≤ δ) :
    ∃ (g : Frame R3) (η : ℝ), Bundle W g η ∧ η ≤ 2*δ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → |inner ℝ i.u f.N| ≤ δ*θ → Tilt f g θ δ := by
  have one : 2*δ ≤ 1 := by unfold tol at small; linarith only [small]
  obtain ⟨g,e,a,b⟩ := rotate (cap i hi) (by linarith only [pd,one])
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image W (fun k => ‖k.u-g.e‖) ⟨i,hi⟩
  have pos : 0 < ‖j.u-g.e‖ := by rw [e]; exact norm_pos_iff.mpr (sub_ne_zero.mpr diff.symm)
  have size : ‖k.u-g.e‖ ≤ 2*δ := by
    rw [e]
    have w := norm_sub_le_norm_sub_add_norm_sub k.u f.e i.u
    rw [norm_sub_rev f.e i.u] at w
    linarith only [w,cap i hi,cap k hk]
  refine ⟨g,_,⟨pos.trans_le (h _ hj),size.trans one,⟨i,hi,e.symm⟩,⟨k,hk,rfl⟩,h⟩,size,?_⟩
  intro θ pθ hθ ti
  exact ⟨pθ,hθ,pd,small,by linarith only [ti,a],b⟩

theorem Near.normal (h : Near W Q D) (base : Near W O D) (hi : i ∈ W) :
    ‖Q-O-inner ℝ i.u (Q-O) • i.u‖ ≤ 2*D := by
  have eq : Q-O-inner ℝ i.u (Q-O) • i.u = i.residual Q - i.residual O := by
    unfold Site.residual Site.foot Site.atStation Site.station
    rw [inner_sub_right]
    module
  rw [eq]
  linarith only [norm_sub_le (i.residual Q) (i.residual O),h i hi,base i hi]

theorem Near.offset (base : Near W O D) (hi : i ∈ W) : ‖(i.inUnits O 1).p‖ ≤ D := by
  simpa only [Site.inUnits,inv_one,one_smul] using
    (show ‖i.foot O-O‖ ≤ D from (norm_sub_rev _ _).le.trans (base i hi))

theorem Bundle.normal (B : Bundle W g η) (h : Near W Q D) (base : Near W O D) :
    ‖Q-O-inner ℝ g.e (Q-O) • g.e‖ ≤ 2*D := by
  obtain ⟨i,hi,e⟩ := B.axis
  rw [← e]
  exact h.normal base hi

end
end Voronoi.Axial
