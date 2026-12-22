import Voronoi.Flips.Degree

/-!
# Each unordered quartet is used at most four times
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

variable {P Q : ℝ × Plane}

theorem Marked.polynomial (h : Marked M P S) :
    ∃ D : Polynomial ℝ, D.natDegree ≤ 4 ∧ D ≠ 0 ∧
      ∀ Q, Marked M Q S → D.eval Q.1 = 0 := by
  cases h with
  | @make i j k l t v o ij ik _ jk _ _ tie e _ simple speed =>
    have H := noncol ij ik jk tie.self_of_nhds.1 tie.self_of_nhds.2
    obtain ⟨D,d,u⟩ := degree M i j k l
    refine ⟨D,d,?_,?_⟩
    · intro z
      have g := ((circ_diff M i j k t).hasDerivAt.mul speed)
      have s : (fun r => circ M i j k r * planeGap (atTime M i r) (atTime M l r) (o r))
          =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [tie] with r A
        rw [← test_at A.1 A.2,← u,z,Polynomial.eval_zero]
      have G := g.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq s)
      apply mul_ne_zero (show circ M i j k t ≠ 0 from H) simple
      simpa only [e,mul_zero,zero_add] using G
    intro Q q
    have B := q.tied (a:=i) (b:=j) (by simp) (by simp)
    have C := q.tied (a:=i) (b:=k) (by simp) (by simp)
    rw [u,test_at B C,q.tied (a:=i) (b:=l) (by simp) (by simp),mul_zero]

theorem times [DecidableEq α] {T : Finset (ℝ × Plane)} (f : ↥T → Finset α)
    (w : ∀ x : T, Marked M x.val (f x)) :
    T.card ≤ 4 * (Finset.univ.image f).card := by
  rw [← Fintype.card_coe,← Finset.card_univ]
  refine Finset.card_le_mul_card_image _ _ ?_
  intro S h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨D,d,n,g⟩ := (w a).polynomial
  refine le_trans (b:=D.roots.toFinset.card)
    (Finset.card_le_card_of_injOn (fun x : T => x.val.1) ?_ ?_)
    ((Multiset.toFinset_card_le _).trans (D.card_roots'.trans d))
  · intro x hx
    change x.val.1 ∈ D.roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots n]
    exact g _ ((Finset.mem_filter.mp hx).2 ▸ w x)
  intro x hx y hy e
  have H := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  exact Subtype.ext ((w x).unique (H.symm ▸ w y) e)

end
end Voronoi.Flips
