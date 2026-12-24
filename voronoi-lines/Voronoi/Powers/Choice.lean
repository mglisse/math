import Voronoi.Powers.Triple

/-!
# For triples a pair can use its direction gap instead
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs

theorem flip (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    width S i x y = width S i y x := max_comm ..

theorem short (f : S.Hit i x y)
    (a : R*Visits.width S i i ≤ S.d i ∨ R ≤ 2) (b : 2*length S i x y < R*width S i x y)
    (p : 0 ≤ R) :
    ShortAt S i x y ∧ Visits.width S i i*length S i x y ≤ width S i x y*S.d i := by
  let h := Visits.width S i i
  have v : width S i x y ≤ h :=
    max_le (Visits.upper _ f.left f.right) (Visits.upper _ f.right f.left)
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  have l := width_le S i x y
  have d : 2 < R := lt_of_mul_lt_mul_right
    ((mul_le_mul_of_nonneg_left l zero_le_two).trans_lt b) w
  have h₀ := a.resolve_right (not_le.mpr d)
  refine ⟨b.trans_le ((mul_le_mul_of_nonneg_left v p).trans h₀),?_⟩
  linarith only [mul_le_mul_of_nonneg_left b.le (w.trans v),
    mul_le_mul_of_nonneg_left h₀ w,mul_nonneg w (S.positive_d _ f.mem).le]

theorem enough (sz : i.card = 3) (f : S.Hit i x y)
    (a : R*Visits.width S i i ≤ S.d i ∨ R ≤ 2) (b : 2*length S i x y < R*width S i x y)
    (p : 0 ≤ R) (c : Bundle.gap (S.L x).u (S.L y).u * S.d i ≤ width S i x y) :
    Soft.Large S 4 i := by
  obtain ⟨d,l⟩ := short f a b p
  intro u mu v mv ne
  by_cases z : S.d i ≤ 2*length S i u v
  · exact .inl (by linarith only [z,S.positive_d _ f.mem])
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  have e := (S.positive_d _ f.mem).le
  right
  left
  change Visits.width S i i*length S i u v ≤ 4*width S i u v*S.d i ∧
    Bundle.gap (S.L v).u (S.L u).u*S.d i ≤ 4*width S i u v
  rcases unique sz f ⟨f.mem,mu,mv,ne⟩ d (lt_of_not_ge z) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [symmetry]
    exact ⟨by linarith only [l,mul_nonneg w e],by linarith only [c,w]⟩
  rw [length_comm,flip]
  exact ⟨by linarith only [l,mul_nonneg w e],by linarith only [c,w]⟩

end
end Voronoi.Powers
