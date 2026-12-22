import Voronoi.Moving.Branch

/-!
# A transverse circle together with its set of labels
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

/-- The extra datum records the unordered set of the four labels. -/
inductive Marked (M : α → Poles.Motion) : (ℝ × Plane) → Finset α → Prop
  | make {i j k l : α} {t v : ℝ} (o : ℝ → Plane)
      (ij : atTime M i t ≠ atTime M j t) (ik : atTime M i t ≠ atTime M k t)
      (il : atTime M i t ≠ atTime M l t) (jk : atTime M j t ≠ atTime M k t)
      (jl : atTime M j t ≠ atTime M l t) (kl : atTime M k t ≠ atTime M l t)
      (tie : ∀ᶠ s in 𝓝 t, planeGap (atTime M i s) (atTime M j s) (o s) = 0 ∧
        planeGap (atTime M i s) (atTime M k s) (o s) = 0)
      (hit : planeGap (atTime M i t) (atTime M l t) (o t) = 0)
      (above : ∀ h, h ≠ i → h ≠ j → h ≠ k → h ≠ l → 0 < gap M i h (vec t (o t)))
      (simple : v ≠ 0)
      (speed : HasDerivAt (fun s => planeGap (atTime M i s) (atTime M l s) (o s)) v t) :
      Marked M (t,o t) {i,j,k,l}

variable {P Q : ℝ × Plane}

theorem mark (h : FlipAt (atTime M) P.1 P.2) : ∃ S, Marked M P S := by
  obtain ⟨t,p⟩ := P
  change FlipAt (atTime M) t p at h
  obtain ⟨i,j,k,l,o,v,rfl,ij,ik,il,jk,jl,kl,_,tie,e,d,ne,s⟩ := h
  refine ⟨_,.make o ij ik il jk jl kl ?_ (sub_eq_zero.mpr e) ?_ ne s⟩
  · simpa only [planeGap,sub_eq_zero] using tie
  intro h a b c e
  rw [gap_at]
  exact sub_pos.mpr (d h a b c e)

theorem noncol (ij : A ≠ B) (ik : A ≠ C) (jk : B ≠ C)
    (b : planeGap A B p = 0) (c : planeGap A C p = 0) :
    area A B C ≠ 0 :=
  Moving.nonzero ij ik jk (sub_eq_zero.mp b) (sub_eq_zero.mp c)

theorem Marked.size (h : Marked M P S) : S.card = 4 := by
  cases h with
  | @make i j k l t v o ij ik il jk jl kl =>
    have diff {u w : α} (d : atTime M u t ≠ atTime M w t) : u ≠ w :=
      fun h => d (h ▸ rfl)
    simp [diff ij,diff ik,diff il,diff jk,diff jl,diff kl]

theorem Marked.distinct (h : Marked M P S) {a b : α} (u : a ∈ S) (v : b ∈ S) (n : a ≠ b) :
    atTime M a P.1 ≠ atTime M b P.1 := by
  cases h with
  | make o ij ik il jk jl kl =>
    simp only [Finset.mem_insert,Finset.mem_singleton] at u v
    rcases u with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl <;> first
      | exact (n rfl).elim
      | assumption
      | exact Ne.symm (by assumption)

theorem Marked.tied (h : Marked M P S) {a b : α} (u : a ∈ S) (v : b ∈ S) :
    planeGap (atTime M a P.1) (atTime M b P.1) P.2 = 0 := by
  cases h with
  | @make i j k l t v₀ o _ _ _ _ _ _ tie e =>
    obtain ⟨f,g⟩ := tie.self_of_nhds
    have eq (z : α) (m : z ∈ ({i,j,k,l} : Finset α)) :
        dist (atTime M z t) (o t)^2 = dist (atTime M i t) (o t)^2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      · rfl
      · exact sub_eq_zero.mp f
      · exact sub_eq_zero.mp g
      · exact sub_eq_zero.mp e
    exact sub_eq_zero.mpr ((eq _ v).trans (eq _ u).symm)

theorem Marked.unique (h : Marked M P S) (h' : Marked M Q S) (t : P.1 = Q.1) :
    P = Q := by
  obtain ⟨s,q⟩ := Q
  cases h with
  | @make i j k l u v o ij ik _ jk _ _ tie =>
    change u = s at t
    subst s
    obtain ⟨f,g⟩ := tie.self_of_nhds
    have H := noncol ij ik jk f g
    have b := h'.tied (a:=i) (b:=j) (by simp) (by simp)
    have c := h'.tied (a:=i) (b:=k) (by simp) (by simp)
    have B := (Moving.shift (atTime M i u) (atTime M j u) (o u) q).symm
    have C := (Moving.shift (atTime M i u) (atTime M k u) (o u) q).symm
    simp only at b c
    rw [b,f,sub_zero] at B
    rw [c,g,sub_zero] at C
    obtain ⟨z,w⟩ := independent H B C
    refine Prod.ext rfl (Eq.symm ?_)
    change q = o u
    ext a
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · exact sub_eq_zero.mp z
    · exact sub_eq_zero.mp w


end
end Voronoi.Flips
