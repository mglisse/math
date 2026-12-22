import Voronoi.Pin.Sites

/-!
# Two protected contacts on the same line either move or join the same group
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

abbrev Joined (S : Sample R3) (N : R3) (θ ρ : ℝ) (z : Finset S.label → R3) (𝒢 : Anchors.Grid L)
    (g : Finset S.label → Finset S.label) :=
  GuardGrid.Network 𝒢 S.M (plot (stretch N θ) S.d z) S.d (Guard.band S) (base S N θ ρ) (ρ/100) g

theorem vertical (z : Finset S.label → R3) {Q : R3 × R3} (m : i ∈ S.M) :
    dist (plot (stretch N θ) S.d z i) (Q,0) =
      max (dist (stretch N θ (z i)) Q) (S.d i) := by
  rw [plot,Prod.dist_eq,Real.dist_eq]
  dsimp only
  rw [sub_zero,abs_of_pos (S.positive_d _ m)]

theorem join_sites (a : Sites τ θ ρ N S z)
    (inside : ∀ i ∈ S.M, plot (stretch N θ) S.d z i ∈ L)
    (pad : GuardGrid.Padded 𝒢 S.M (plot (stretch N θ) S.d z) S.d) :
    ∃ g, Joined S N θ ρ z 𝒢 g := by
  have pos := a.size.pr
  apply GuardGrid.Scene.connect
  refine ⟨inside,S.positive_d,pad,by positivity,by linarith only [a.size.tiny],
    fun _ _ _ _ => plot_d (S:=S),?_,?_,?_⟩
  · intro i m j n h
    refine le_antisymm (a.same m n h) (a.same n m ?_)
    rw [dist_comm,max_comm]
    exact h
  · rintro i m _ ⟨x,h,_,rfl⟩
    rw [vertical _ m,dist_comm]
    exact max_le (a.spread m h) le_rfl
  · rintro i m _ ⟨x,_,e,rfl⟩ j n t
    rw [vertical _ n,max_le_iff] at t
    exact ⟨a.compare n m e (by linarith only [t.1,mul_pos pos (S.positive_d i m)]),t.2⟩

theorem advance (a : Sites τ θ ρ N S z) (u : Joined S N θ ρ z 𝒢 g)
    (hi : Close S N θ ρ i x) (hj : Close S N θ ρ j x)
    (gap : 100000*S.d i ≤ ρ*S.d j) (diff : g i ≠ g j) :
    ρ*S.d i ≤ dist (S.Q j x) (S.Q i x) := by
  obtain ⟨y,e,_⟩ := id hi
  obtain ⟨v,f,_⟩ := id hj
  have m := e.mem
  have n := f.mem
  have d := S.positive_d _ m
  have t := mul_le_mul_of_nonneg_right a.size.tiny d.le
  by_contra! h
  have w : dist (stretch N θ (S.Q j x)) (stretch N θ (S.Q i x)) ≤ ρ*S.d i := by
    rw [a.gauge.along _ n _ m _ f.left e.left]
    exact h.le
  have b : Guard.band S j = Guard.band S i := by
    refine le_antisymm (a.bands _ n _ m (protect a.toCone a.normals a.size hi n f.left w))
      (a.bands _ m _ n (protect a.toCone a.normals a.size hj m e.left ?_))
    rw [dist_comm]
    linarith only [w,t,d,gap]
  apply diff
  apply Eq.symm
  apply u.join n m b (x:=(stretch N θ (S.Q j x),0)) ⟨x,f.left,hj,rfl⟩
  rw [vertical _ m]
  refine max_le ?_ (by linarith only [d,gap])
  linarith only [gap,d,t,w,a.spread m e.left,
    dist_triangle_left (stretch N θ (z i)) (stretch N θ (S.Q j x)) (stretch N θ (S.Q i x)),
    dist_comm (stretch N θ (z i)) (stretch N θ (S.Q i x)),
    dist_comm (stretch N θ (S.Q j x)) (stretch N θ (S.Q i x))]

end
end Voronoi.Pin
