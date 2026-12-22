import Voronoi.Guard.Sites

/-!
# Constructing the groups at protected windows
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}

abbrev Joined (S : Sample R3 χ) (z : Finset S.label → R3) (𝒢 : Anchors.Grid L) (ρ : ℝ)
    (g : Finset S.label → Finset S.label) :=
  GuardGrid.Network 𝒢 S.M (place S z) S.d (band S) (base S ρ) (ρ/100) g

theorem vertical (z : Finset S.label → R3) {Q : R3} (m : i ∈ S.M) :
    dist (place S z i) (Q,0) = max (dist (z i) Q) (S.d i) := by
  rw [place,Prod.dist_eq,Real.dist_eq]
  dsimp only
  rw [sub_zero,abs_of_pos (S.positive_d _ m)]

theorem join_sites (a : Sites K ρ S z) (pos : 0 < ρ) (high : ρ ≤ 1)
    (inside : ∀ i ∈ S.M, place S z i ∈ L) (pad : GuardGrid.Padded 𝒢 S.M (place S z) S.d) :
    ∃ g, Joined S z 𝒢 ρ g := by
  apply GuardGrid.Scene.connect
  refine ⟨inside,S.positive_d,pad,by positivity,by linarith only [high],
    fun _ _ _ _ => limit_d,?_,?_,?_⟩
  · intro i m j n h
    refine le_antisymm (a.same pos high m n h) (a.same pos high n m ?_)
    rw [dist_comm,max_comm]
    exact h
  · rintro i m _ ⟨x,h,_,rfl⟩
    rw [vertical _ m,dist_comm]
    exact max_le (a.spread m h) le_rfl
  · rintro i m _ ⟨x,_,e,rfl⟩ j n t
    rw [vertical _ n,max_le_iff] at t
    exact ⟨a.compare n m e (by linarith only [t.1,mul_pos pos (S.positive_d i m)]),t.2⟩

theorem same_band (p : Tuning P A H B K c M γ ρ) (w : Patch A H S) (a : Sites K ρ S z)
    (e : Clash (S.inUnits O one_pos) (4*K) γ ρ i j) : band S i = band S j := by
  have m : i ∈ S.M := e.left.mem
  have n : j ∈ S.M := e.right.mem
  have h := e.toPair.comparable (w.shift O) (by linarith only [p.gap])
  change S.r i/1 ≤ 4*(4*K)*(S.r j/1) ∧ S.r j/1 ≤ 4*(4*K)*(S.r i/1) at h
  rw [div_one,div_one,show 4*(4*K) = 16*K by ring] at h
  exact le_antisymm (a.bands _ m _ n (h.1.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.positive_r _ n).le)))
    (a.bands _ n _ m (h.2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.positive_r _ m).le)))

end
end Voronoi.Guard
