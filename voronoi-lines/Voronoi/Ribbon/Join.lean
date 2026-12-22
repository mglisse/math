import Voronoi.Ribbon.Sites

/-!
# Different groups force a radius gap at a nearby contact
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C H K M R T ρ κ : ℝ}
variable {n q D l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

def base (S : Sample R3 χ) (i : Finset S.label) (q : R3 × ℝ) :=
  ∃ x ∈ i, q = (S.Q i x,0)

abbrev Joined (S : Sample R3 χ) (z : Finset S.label → R3) (𝒢 : Anchors.Grid L) (ε : ℝ)
    (g : Finset S.label → Finset S.label) :=
  GuardGrid.Network 𝒢 S.M (place S z) S.d (Guard.band S) (base S) (ε/100) g

theorem join_sites (a : Sites P S N Z c ε M θ h z)
    (inside : ∀ i ∈ S.M, place S z i ∈ L) (pad : GuardGrid.Padded 𝒢 S.M (place S z) S.d) :
    ∃ g, Joined S z 𝒢 ε g := by
  have pos := a.tune.pe
  apply GuardGrid.Scene.connect
  refine ⟨inside,S.positive_d,pad,by positivity,by linarith only [a.tune.limit],
    fun _ _ _ _ => limit_d,?_,?_,?_⟩
  · intro i m j n h
    refine le_antisymm (a.same n m h) (a.same m n ?_)
    rw [dist_comm,max_comm]
    exact h
  · rintro i m _ ⟨x,e,rfl⟩
    rw [Guard.vertical _ m,dist_comm]
    exact max_le (a.spread m e) le_rfl
  · rintro i m _ ⟨x,e,rfl⟩ j n t
    rw [Guard.vertical _ n,max_le_iff] at t
    exact ⟨a.safe m e n t.1 (by linarith only [t.2,
      mul_le_mul_of_nonneg_right a.tune.limit (S.positive_d _ m).le,S.positive_d _ m]),t.2⟩

theorem ahead (a : Sites P S N Z c ε M θ h z) (u : Joined S z 𝒢 ε g)
    (p : Pose (S.inUnits O one_pos) i) (t : Pose (S.inUnits O one_pos) j)
    (e : x ∈ j) (s : ‖(S.inUnits O one_pos).Q j x‖ ≤ tol ε*(S.inUnits O one_pos).d j)
    (gap : 1000000*S.d i ≤ ε*S.d j) (diff : g i ≠ g j) :
    jump M*‖(S.inUnits O one_pos).X i‖ ≤ ‖(S.inUnits O one_pos).X j‖ := by
  have m : i ∈ S.M := p.mem
  have n : j ∈ S.M := t.mem
  have l : ‖(S.inUnits O one_pos).Q j x‖ ≤ ε/1000000*(S.d j/1) := s
  rw [Sample.shift,div_one] at l
  obtain ⟨v,hv,eq⟩ := a.contact i m
  have d : ‖(S.inUnits O one_pos).Q i v‖ ≤ 201*(S.d i/1) := p.size _ hv
  rw [Sample.shift,div_one,← eq] at d
  have q : dist (z i) (S.Q j x) ≤ ε/100*S.d j := by
    linarith only [d,l,gap,dist_triangle_right (z i) (S.Q j x) O,S.positive_d _ m]
  have low := a.safe n e m (by linarith only [q,gap,S.positive_d _ m])
    (by linarith only [gap,S.positive_d _ m,mul_le_mul_of_nonneg_right a.tune.limit (S.positive_d _ n).le])
  have b₀ : 4*jump M*S.r i < S.r j := by
    by_contra! deny
    apply diff
    apply Eq.symm
    apply u.join n m (le_antisymm (a.bands _ n _ m deny) low) (x:=(S.Q j x,0)) ⟨x,e,rfl⟩
    rw [Guard.vertical _ m]
    exact max_le q (by linarith only [gap,S.positive_d _ m])
  have left : ‖(S.inUnits O one_pos).X i‖ ≤ 2*(S.r i/1) :=
    (lengths p ((a.shift O).length _ m)).1
  have right : S.r j/1 ≤ 2*‖(S.inUnits O one_pos).X j‖ :=
    (lengths t ((a.shift O).length _ n)).2
  rw [div_one] at left right
  linarith only [mul_le_mul_of_nonneg_left left (by linarith only [jump_large a.tune.big] : 0 ≤ jump M),b₀,right]

end
end Voronoi.Ribbon

