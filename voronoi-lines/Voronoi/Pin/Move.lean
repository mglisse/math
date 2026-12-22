import Voronoi.Pin.Protect

/-!
# Successive pairs of small contacts in different groups must move
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Settings (τ ρ c : ℝ) : Prop extends Small τ ρ where
  pc : 0 < c
  angle : c ≤ τ
  reach : 100*c ≤ ρ

theorem settings (p : 0 < τ) : ∃ ρ c, Settings τ ρ c := by
  obtain ⟨ρ,b⟩ := choose_small p
  have t := b.pr
  refine ⟨ρ,min τ (ρ/100),b,by positivity,min_le_left _ _,?_⟩
  linarith only [min_le_right τ (ρ/100)]

theorem Settings.cap (z : Settings τ ρ c) : c ≤ 1 := by linarith only [z.reach,z.tiny]

/-- Every pair which fails the large-contact test has two protected ends.
Both are small compared to the distance which protection controls. -/
theorem ends (p : Cone τ θ N S) (z : Settings τ ρ c)
    (a : S.Hit i x y) (tiny : ¬Room S S.d c θ i x y)
    (h : u = x ∨ u = y) :
    Close S N θ ρ i u ∧ ‖S.Q i u‖ ≤ ρ/2*S.d i := by
  unfold Room at tiny
  have sm := mul_le_mul_of_nonneg_right z.reach (mul_pos p.pt (S.positive_d _ a.mem)).le
  have pos := mul_pos (mul_pos z.pc p.pt) (S.positive_d _ a.mem)
  have f : θ*dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤
      ‖(S.L x).p-(S.L y).p‖+θ*(‖S.Q i x‖+‖S.Q i y‖) :=
    stretched_chord _ _ p.pt p.unit _ (p.close a.mem a.left) (p.close a.mem a.right)
  have e : dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤ ρ*S.d i := by
    apply le_of_mul_le_mul_left _ p.pt
    linarith only [f,sm,tiny,norm_sub_le (S.L x).p (S.L y).p,pos]
  constructor
  · rcases h with rfl|rfl
    · exact ⟨y,a,e⟩
    exact ⟨x,a.symm,(dist_comm _ _).le.trans e⟩
  apply le_of_mul_le_mul_left _ p.pt
  have t := mul_nonneg p.pt.le (norm_nonneg (S.Q i x))
  have r := mul_nonneg p.pt.le (norm_nonneg (S.Q i y))
  have px := norm_nonneg (S.L x).p
  have py := norm_nonneg (S.L y).p
  rcases h with rfl|rfl <;> linarith only [t,r,sm,tiny,pos,px,py]

/-- Between steps there is no stationary protected contact on a shared line. -/
def Free (N : R3) (θ ρ : ℝ) (A : Series S S.d n K) :=
  ∀ t v, t < v → ∀ i ∈ A.part t, ∀ j ∈ A.part v, ∀ x,
    Close S N θ ρ i x → Close S N θ ρ j x →
      ρ*S.d i ≤ dist (S.Q j x) (S.Q i x)

def quiet (A : Series S S.d n K) (c θ : ℝ) (t : Fin n) (x y : S.label) :=
  ∃ i ∈ A.part t, S.Hit i x y ∧ ¬Room S S.d c θ i x y

theorem travel (p : Cone τ θ N S) (z : Settings τ ρ c) {A : Series S S.d n K}
    (free : Free N θ ρ A) {t v : Fin n} (lt : t < v)
    (h : quiet A c θ t x y) (m : j ∈ A.part v) (a : S.Hit j x y)
    (small : ¬Room S S.d c θ j x y)
    (low : ∀ i ∈ A.part t, d ≤ S.d i)
    (b : u = x ∨ u = y) : ρ/2*d ≤ ‖S.Q j u‖ := by
  obtain ⟨i,hi,e,f⟩ := h
  obtain ⟨l,s⟩ := ends p z e f b
  have r := free _ _ lt i hi j m u l (ends p z a small b).1
  rw [dist_eq_norm] at r
  linarith only [r,s,norm_sub_le (S.Q j u) (S.Q i u),mul_le_mul_of_nonneg_left (low _ hi) z.pr.le]

end
end Voronoi.Pin
