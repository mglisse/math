import Voronoi.Transverse.Scene

/-!
# Common pairs surviving a restriction of the marks
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {F : S.label → S.label → Prop} {U : Finset (Finset S.label)}

/-- With a common edge one can keep just the witnesses. The ambient
set of competitors is unchanged, so the exact-winner equations persist. -/
theorem retain (sub : U ⊆ S.M) (part : Fin b → Finset (Finset S.label))
    (ne : ∃ x y, F x y)
    (pick : ∀ ⦃x y⦄, F x y → ∀ t, ∃ i ∈ part t, i ∈ U ∧ S.Hit i x y)
    (gaps : ∀ ⦃t u⦄, t < u → ∀ i ∈ part t, i ∈ U → ∀ j ∈ part u, j ∈ U →
       K*S.d i < S.d j) :
    ∃ A : Series (S.within U sub) S.d b K, ∀ ⦃x y⦄, F x y → A.record x y := by
  let T := S.within U sub
  let f := fun t => (part t).filter fun i => i ∈ U
  have full (t) : (f t).Nonempty := by
    obtain ⟨x,y,h⟩ := ne
    obtain ⟨i,a,c,_⟩ := pick h t
    exact ⟨i,mem_filter.mpr ⟨a,c⟩⟩
  have k (t) : f t ⊆ T.M := fun _ h => (mem_filter.mp h).2
  let A : Series T S.d b K := ⟨f,k,full,fun _ _ lt i hi j hj =>
    gaps lt _ (mem_filter.mp hi).1 (k _ hi) _ (mem_filter.mp hj).1 (k _ hj)⟩
  refine ⟨A,?_⟩
  intro x y g t
  obtain ⟨i,a,c,h⟩ := pick g t
  exact ⟨i,mem_filter.mpr ⟨a,c⟩,c,h.left,h.right,h.ne⟩

theorem narrow (A : Series S S.d b K) (sub : U ⊆ S.M)
    (ne : ∃ x y, F x y)
    (pick : ∀ ⦃x y⦄, F x y → ∀ t, ∃ i ∈ A.part t, S.Hit i x y ∧ i ∈ U) :
    ∃ B : Series (S.within U sub) S.d b K, ∀ ⦃x y⦄, F x y → B.record x y :=
  retain sub A.part ne
    (fun _ _ g t => by
      obtain ⟨i,h,m,e⟩ := pick g t
      exact ⟨i,h,e,m⟩)
    (fun _ _ lt i hi _ j hj _ => A.gaps lt i hi j hj)

/-- The geometric assumptions are local to the support of an observation. -/
def Separated (τ : ℝ) (S : Sample R3) : Prop :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    |inner ℝ (S.L x).u (S.L y).u| ≤ 1-τ ∧ τ*S.d i ≤ dist (S.Q i x) (S.Q i y)

theorem Separated.sub (h : Separated τ S) (u : U ⊆ S.M) : Separated τ (S.within U u) :=
  fun i hi => h i (u hi)

/-- Constants fixed before the orders or the sample size are chosen. -/
structure Parameters (τ K η ε B : ℝ) extends Ratios K η ε B where
  positive : 0 < τ
  bound : K = 4/τ
  small_angle : η ≤ 1/4
  short_chord : 4*η ≤ τ
  small_offset : 0 < ε

theorem parameters (p : 0 < τ) : ∃ K η ε B, Parameters τ K η ε B := by
  let K := 4/τ
  let η := min (τ/4) (1/4)
  have pk : 0 < K := by unfold K; positivity
  have pe : 0 < η := by unfold η; positivity
  have sm : η ≤ 1/4 := min_le_right _ _
  let ε := min (η/4) (η^2/(10000*K))
  refine ⟨K,η,ε,250000/η^2,⟨⟨pk,pe,by linarith only [sm],min_le_left _ _,?_,?_⟩,
    p,rfl,sm,?_,by unfold ε; positivity⟩⟩
  · exact (le_div_iff₀' (by positivity : 0 < 10000*K)).mp (min_le_right _ _)
  · rw [mul_div_cancel₀ _ (by positivity)]
  · linarith only [show η ≤ τ/4 from min_le_left _ _]

end
end Voronoi.Transverse
