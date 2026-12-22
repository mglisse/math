import Voronoi.Paths.Data

/-!
# Slack in a pair of empty-ball tests
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

/-- The extra observation is already included. The scale E permits
its radius and its normal to differ from the others. -/
structure Cluster (S : Sample R3 χ) (C : Finset (Contact S)) (Q : R3) (b D E ε : ℝ) : Prop where
  pd : 0 < D
  pe : 0 < E
  ok : ∀ p ∈ C, valid S p
  radii : ∀ p ∈ C, D / S.r p.1 ≤ 2*E
  tilt : ∀ p ∈ C, ∀ q ∈ C, b * ‖aim S p-aim S q‖ ≤ 2*E
  span : ∀ p ∈ C, Span S C b (ε*D) Q (loc S p)

def Major (S : Sample R3 χ) (C : Finset (Contact S)) (M : ℝ) :=
  ∀ p ∈ C, ∀ q ∈ C, |inner ℝ (dir S p) (aim S q)| ≤ M

theorem Major.controls (major : Major S C₀ M) (h : p₁ ∈ C₀) (l : p₂ ∈ C₀) :
    Controls S C₀ (aim S p₁-aim S p₂) (2*M) := by
  intro p m
  rw [inner_sub_right,two_mul]
  exact (abs_sub ..).trans (add_le_add (major _ m _ h) (major _ m _ l))

namespace Cluster
variable (p : Cluster S C₀ Q b D E ε)
include p

theorem span₂ (h : p₁ ∈ C₀) (l : p₂ ∈ C₀) :
    Span S C₀ b (2*ε*D) (loc S p₁) (loc S p₂) := by
  rw [mul_assoc,two_mul]
  exact (p.span _ h).reverse.add (p.span _ l)

theorem basic (h : p₁ ∈ C₀) (l : p₂ ∈ C₀)
    (s : Setup c ε η J) :
    inner ℝ (aim S p₁) (loc S p₂-loc S p₁) ≤ 2*ε*D*E := by
  have a := (p.span₂ h l).near
  have f : ‖loc S p₂-loc S p₁‖ ≤ D := by
    linarith only [a,mul_le_mul_of_nonneg_right s.tiny p.pd.le,
      mul_le_mul_of_nonneg_right s.ec p.pd.le,p.pd]
  obtain ⟨m,x⟩ := p.ok _ h
  have pr := S.positive_r _ m
  have b : 2*S.r p₁.1*inner ℝ (aim S p₁) (loc S p₂-loc S p₁) ≤
      ‖loc S p₂-loc S p₁‖^2 := support m x p₂.1 p₂.2
  have d := (div_le_iff₀ pr).mp (p.radii _ h)
  apply le_of_mul_le_mul_left _ pr
  linarith only [b,mul_le_mul a f (norm_nonneg _) ((norm_nonneg _).trans a),
    mul_le_mul_of_nonneg_left d ((norm_nonneg _).trans a)]

theorem slack (h : p₁ ∈ C₀) (l : p₂ ∈ C₀) (s : Setup c ε η J)
    (major : Major S C₀ M) (nm : 0 ≤ M) :
    inner ℝ (aim S p₂) (loc S p₂-loc S p₁) ≤ 8*ε*D*(M+E) := by
  have a := (p.span₂ h l).test _ _ (by positivity) (major.controls l h)
  rw [inner_sub_right,real_inner_comm (aim S p₂) _,real_inner_comm (aim S p₁) _] at a
  have r := mul_pos s.pe p.pd
  linarith only [p.basic h l s,(abs_le.mp a).2,
    mul_le_mul_of_nonneg_left (p.tilt _ l _ h) r.le,mul_pos r p.pe,
    mul_nonneg r.le nm]

/-- Test the line at the first contact against the second ball. -/
theorem shifted (h : p₁ ∈ C₀) (l : p₂ ∈ C₀) (s : Setup c ε η J)
    {t : ℝ} (et : |t| = c/2*D) :
    t*inner ℝ (dir S p₁) (aim S p₂) ≤ inner ℝ (aim S p₂) (loc S p₂-loc S p₁)+c*c*D*E := by
  let G := loc S p₁-loc S p₂
  let U := dir S p₁
  have e : ‖G+t • U‖ ≤ c*D := by
    have d := norm_add_le G (t • U)
    rw [norm_smul,Real.norm_eq_abs,et,show ‖U‖ = 1 from (S.L p₁.2).unit,mul_one] at d
    have q : ‖G‖ ≤ 2*ε*D := (p.span₂ l h).near
    have w : 4*ε ≤ c := by linarith only [s.small,s.cube,s.sq,s.pe]
    linarith only [d,q,mul_le_mul_of_nonneg_right w p.pd.le]
  obtain ⟨m,x⟩ := p.ok _ l
  have z : 2*S.r p₂.1*inner ℝ (aim S p₂) (G+t • U) ≤ ‖G+t • U‖^2 :=
    Aspect.test_shift m x p₁.2 p₁.1 t
  rw [inner_add_right,real_inner_smul_right,real_inner_comm U (aim S p₂)] at z
  have pr := S.positive_r _ m
  have d := (div_le_iff₀ pr).mp (p.radii _ l)
  have f := mul_le_mul_of_nonneg_left d (mul_pos (mul_pos s.pos s.pos) p.pd).le
  rw [← neg_sub (loc S p₁),inner_neg_right]
  change t*inner ℝ U (aim S p₂) ≤ -inner ℝ (aim S p₂) G+_
  apply le_of_mul_le_mul_left _ pr
  linarith only [f,z,pow_le_pow_left₀ (norm_nonneg _) e 2]

end Cluster

end
end Voronoi.Paths
