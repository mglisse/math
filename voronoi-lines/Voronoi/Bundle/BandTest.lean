import Voronoi.Bundle.Band

/-!
# The ordinary diameter test inside a stretched band
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem tags (p : 0 < δ) :
    ∃ n : ℕ, ∀ h : ℝ, 0 < h → ∃ f : R3 → Fin n, ∀ X Y : R3,
       ‖X‖ ≤ h → ‖Y‖ ≤ h → f X = f Y → ‖X-Y‖ ≤ δ*h := by
  obtain ⟨n,f,g⟩ := mesh R3 1 p
  refine ⟨n,fun h a => ⟨fun X => f (h⁻¹ • X),?_⟩⟩
  intro X Y u v e
  have t (U : R3) (b : ‖U‖ ≤ h) : ‖h⁻¹ • U‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ a,mul_one]
    exact b
  have z := g _ _ (t _ u) (t _ v) e
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ a,mul_comm h] at z
  exact z.le

/-- Repeated pairs with at least one foot on the diameter scale. -/
def active (A : Series S S.d n K) (c : ℝ) (x y : S.label) :=
  ∀ t, ∃ i ∈ A.part t, S.Hit i x y ∧ 6*c*S.d i ≤ ‖S.Q i x‖+‖S.Q i y‖

theorem active_test (V : Motion χ) (P : Angles χ) (a : 0 < c) (b : c ≤ 1) :
    ∃ (K : ℝ) (n : ℕ) (f : ℕ → ℕ), Slow f ∧ ∀ q (S : Sample R3 χ) θ h,
      Positioned S → Band c θ h S →
      ∀ A : Series S S.d n K, Sparse univ (active A c) q (f (levels S.n)) := by
  let p := P.atQ 0
  obtain ⟨R,r₀⟩ := rise a p.pos (by linarith only [p.large] : 0 < p.K)
  obtain ⟨K,d₀⟩ := get_gap a b p.pos R
  obtain ⟨k₀,z,sz⟩ := mesh R3 1 (half_pos p.pos)
  obtain ⟨m,cut⟩ := tags (by positivity : 0 < c/64)
  let α := Fin k₀ × Fin m × Fin m
  let l := Fintype.card (Keys α)
  let n := length V P l
  refine ⟨K,n+2,_,slow V P l n,?_⟩
  intro q S θ h pos w A
  obtain ⟨f,g⟩ := cut h w.positive
  let code := fun i x y => (z (view S i), f (S.L x).p, f (S.L y).p)
  let L : Choice S α := fun r i x y => Chord S c θ h i x y ∧
    Fine S c θ h i ∧ 402*h ≤ p.δ*c^2*S.d i ∧ code i x y = r
  suffices d : Rule P A c R L (active A c) by exact d.count V q le_rfl
  refine ⟨a,b,r₀.one,d₀.high,d₀.jump,S.positive_d,fun _ _ => le_rfl,?_,?_,?_,?_⟩
  · intro t x y r
    obtain ⟨i,m₀,hit,sum⟩ := r (innerStep t)
    refine ⟨i,m₀,?_⟩
    have rec₀ : A.record x y := by
      intro t
      obtain ⟨j,hj,e,_⟩ := r t
      exact ⟨j,hj,e⟩
    refine admit a b le_rfl (pos _ hit.mem) hit rec₀ (fun _ _ e => e.flip) sum ?_
    intro u v _ z₀ _ small big
    obtain ⟨k₁,k₂⟩ := w.low d₀ t m₀
    obtain ⟨j₁,j₂⟩ := w.high d₀ t m₀
    have q₀ := pose b z₀ (w.length _ z₀.mem) small
    have left := w.offsets _ z₀.mem _ z₀.left
    have right := w.offsets _ z₀.mem _ z₀.right
    have q₁ : Visit S c i u v := ⟨q₀,z₀,a,b,small,big,right.trans k₁⟩
    refine ⟨_,⟨q₁,w.positive,left,right,?_,?_,w.turn z₀,w.step⟩,j₂,k₂,rfl⟩
    · linarith only [j₁,w.across z₀]
    linarith only [k₁,mul_le_mul_of_nonneg_right b q₀.pd.le,q₀.pd]
  · rintro _ i x y ⟨m₀,_⟩
    exact mul_le_of_le_one_left m₀.pd.le b
  · rintro k i x y ⟨s,_,_,e⟩ j u v ⟨t,_,_,r⟩
    exact (sz _ _ s.unit.le t.unit.le (congrArg Prod.fst (e.trans r.symm))).le
  intro q G Z k T
  have u₀ : Fixed c θ h Z := by
    refine ⟨fun t e => (T t e).1,fun t e => (T t e).2.1,fun t e => (T t e).2.2.1,?_⟩
    intro e r
    let j : Fin (p.b+2) := 0
    have k₁ := (T j e).1
    have k₂ := (T j r).1
    have l₀ := congrArg Prod.snd ((T j r).2.2.2.trans (T j e).2.2.2.symm)
    have u := g _ _ k₂.left k₁.left (congrArg Prod.fst l₀)
    have v := g _ _ k₂.right k₁.right (congrArg Prod.snd l₀)
    constructor <;> unfold close <;> linarith only [u,v]
  exact u₀.test_graph P q r₀

theorem band_test (V : Motion χ) (P : Angles χ) (a : 0 < c) (b : c ≤ 1) :
    Repeated (χ:=χ) (fun S => Positioned S ∧ (∃ θ h, Band c θ h S) ∧
      ∀ ⦃i x y⦄, S.Hit i x y → 6*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) := by
  obtain ⟨K,n,f,l,t⟩ := active_test V P a b
  refine ⟨K,n,f,l,?_⟩
  rintro q S ⟨pos,⟨θ,h,w⟩,sep⟩ A
  refine (t q S θ h pos w A).mono ?_
  intro x y g v
  obtain ⟨i,m,e⟩ := g v
  have z := sep e
  rw [dist_eq_norm] at z
  exact ⟨i,m,e,z.trans (norm_sub_le _ _)⟩

end
end Voronoi.Bundle
