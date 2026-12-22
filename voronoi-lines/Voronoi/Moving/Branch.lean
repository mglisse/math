import Voronoi.Moving.Lift

/-!
# Continuing the isolated center to all sufficiently small thicknesses
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

structure Witness (M : α → Poles.Motion) (δ : ℝ) (X : R3) (i j k l : α) : Prop where
  tie : system M i j k l δ X = 0
  above : ∀ h, h ≠ i → h ≠ j → h ≠ k → h ≠ l → 0 < delta M i h δ X
  single : ∀ᶠ Y in 𝓝 X, system M i j k l δ Y = 0 → Y = X

variable [Fintype α]

theorem branch (f : Full (equations M i j k l) X) (z : equations M i j k l X = 0)
    (above : ∀ h, h ≠ i → h ≠ j → h ≠ k → h ≠ l → 0 < gap M i h X) :
    ∃ G : ℝ → R3, G 0 = X ∧ ContinuousAt G 0 ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), Witness M δ (G δ) i j k l := by
  let F := system M i j k l
  have E : F 0 = equations M i j k l := system_zero M i j k l
  obtain ⟨g,e,a,b⟩ := box_inverse (F:=F) (c:=0) (x:=X)
    (by rwa [E]) (system_cd M i j k l).contDiffAt
  have zero : F 0 X = 0 := by rwa [E]
  rw [zero] at e a
  let G (δ) := g δ 0
  have c : ContinuousAt (fun z : ℝ × Z => g z.1 z.2) (0,0) := a.self_of_nhds.2
  have U : ContinuousAt (fun δ : ℝ => (δ,(0:Z))) 0 := by fun_prop
  have D : ContinuousAt G 0 := c.comp (f:=fun δ : ℝ => (δ,(0:Z))) (x:=0) U
  have q : G 0 = X := e
  have S : ContinuousAt (fun δ => (δ,G δ)) 0 := continuousAt_id.prodMk D
  have unique : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ᶠ Y in 𝓝 (G δ), F δ Y = 0 → Y = G δ := by
    have H := eventually_eventually_nhds.mpr b
    rw [← q] at H
    filter_upwards [S.eventually H] with δ x
    have t : ContinuousAt (fun Y : R3 => (δ,Y)) (G δ) := by fun_prop
    filter_upwards [t.eventually x] with Y w h
    change g δ (F δ Y) = Y at w
    rw [h] at w
    exact w.symm
  have away (h) : ∀ᶠ δ in 𝓝 (0:ℝ), h ≠ i → h ≠ j → h ≠ k → h ≠ l →
      0 < delta M i h δ (G δ) := by
    by_cases v : h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ h ≠ l
    · have h₀ : 0 < delta M i h 0 (G 0) := by
        rw [q,delta_zero]
        exact above h v.1 v.2.1 v.2.2.1 v.2.2.2
      have t : ContinuousAt (fun δ => delta M i h δ (G δ)) 0 :=
        (delta_cd M i h).continuous.continuousAt.comp (f:=fun δ => (δ,G δ)) (x:=0) S
      exact (continuousAt_const.eventually_lt t h₀).mono fun _ e _ _ _ _ => e
    exact Eventually.of_forall fun _ x y z w => (v ⟨x,y,z,w⟩).elim
  refine ⟨G,q,D,?_⟩
  filter_upwards [U.eventually a,eventually_all.mpr away,unique] with δ f r w
  exact ⟨f.1,r,w⟩

theorem persist (H : FlipAt (atTime M) t p) :
    ∃ G : ℝ → R3, G 0 = vec t p ∧ ContinuousAt G 0 ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), ∃ i j k l, Witness M δ (G δ) i j k l := by
  obtain ⟨i,j,k,l,o,v,rfl,ij,ik,_,jk,_,_,_,tie,e,d,ne,s⟩ := H
  have H := nonzero ij ik jk tie.self_of_nhds.1 tie.self_of_nhds.2
  have a : ∀ᶠ x in 𝓝 t, planeGap (atTime M i x) (atTime M j x) (o x) = 0 ∧
      planeGap (atTime M i x) (atTime M k x) (o x) = 0 := by
    simpa only [planeGap,sub_eq_zero] using tie
  have b := sub_eq_zero.mpr e
  have f := rank H o a b ne s
  have z : equations M i j k l (vec t (o t)) = 0 := by
    simp only [equations,gap_at,Prod.mk_eq_zero]
    exact ⟨a.self_of_nhds.1,a.self_of_nhds.2,b⟩
  obtain ⟨G,u,c,w⟩ := branch f z
    (by intro h a b c e; rw [gap_at]; exact sub_pos.mpr (d h a b c e))
  exact ⟨G,u,c,w.mono fun _ h => ⟨_,_,_,_,h⟩⟩

end
end Voronoi.Moving
