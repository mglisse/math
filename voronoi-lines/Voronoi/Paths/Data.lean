import Voronoi.Scales.Turn

/-!
# Linear tests for displacement along a collection of lines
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

abbrev Contact (S : Sample R3 χ) := Finset S.label × S.label

def loc (S : Sample R3 χ) (p : Contact S) := S.Q p.1 p.2
def aim (S : Sample R3 χ) (p : Contact S) := normal S p.1 p.2
def dir (S : Sample R3 χ) (p : Contact S) := (S.L p.2).u
def valid (S : Sample R3 χ) (p : Contact S) := p.1 ∈ S.M ∧ p.2 ∈ p.1

def Controls (S : Sample R3 χ) (C : Finset (Contact S)) (Z : R3) (M : ℝ) :=
  ∀ p ∈ C, |inner ℝ (dir S p) Z| ≤ M

/-- A displacement with length budget d along the permitted directions
and an error budget b*d. Only its linear tests are needed. -/
structure Span (S : Sample R3 χ) (C : Finset (Contact S)) (b d : ℝ) (X Y : R3) : Prop where
  near : ‖Y-X‖ ≤ d
  test : ∀ Z M, 0 ≤ M → Controls S C Z M →
    |inner ℝ (Y-X) Z| ≤ d*(M+b*‖Z‖)

namespace Span

theorem zero : Span S C₀ b 0 X X := by
  constructor <;> simp

theorem more (h : Span S C₀ b d X Y) (pb : 0 < b) (le : d ≤ D) :
    Span S C₀ b D X Y := by
  refine ⟨h.near.trans le,fun Z M m v => (h.test Z M m v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right le (by positivity)

theorem enlarge {C' : Finset (Contact S)} (h : Span S C₀ b d X Y) (f : C₀ ⊆ C') :
    Span S C' b d X Y :=
  ⟨h.near,fun Z M m v => h.test Z M m (fun _ k => v _ (f k))⟩

theorem add (h : Span S C₀ b d X Y) (l : Span S C₀ b D Y U) :
    Span S C₀ b (d+D) X U := by
  refine ⟨?_,?_⟩
  · linarith only [norm_sub_le_norm_sub_add_norm_sub U Y X,l.near,h.near]
  intro Z M m v
  rw [← sub_add_sub_cancel U Y X,inner_add_left,add_mul,add_comm]
  exact (abs_add_le ..).trans (add_le_add (h.test _ _ m v) (l.test _ _ m v))

theorem reverse (h : Span S C₀ b d X Y) : Span S C₀ b d Y X := by
  refine ⟨(norm_sub_rev _ _).trans_le h.near,?_⟩
  intro Z M m v
  rw [← neg_sub Y X,inner_neg_left,abs_neg]
  exact h.test _ _ m v

theorem project (h : p₀ ∈ C₀) (n : ‖Y-X‖ ≤ d)
    (a : ‖Height.h (dir S p₀) (Y-X)‖ ≤ b*d) : Span S C₀ b d X Y := by
  refine ⟨n,?_⟩
  intro Z M m v
  have u : ‖dir S p₀‖ = 1 := (S.L p₀.2).unit
  have l := mul_le_mul ((Height.z_bound u (Y-X)).trans n)
    (v _ h) (abs_nonneg _) ((norm_nonneg _).trans n)
  have f := (abs_real_inner_le_norm (Height.h (dir S p₀) (Y-X)) Z).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  conv_lhs => rw [← Height.split (dir S p₀) (Y-X),inner_add_left,real_inner_smul_left]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  linarith only [f,l]

theorem same (pb : 0 < b) (h : (i,x) ∈ C₀) (n : ‖S.Q j x-S.Q i x‖ ≤ d) :
    Span S C₀ b d (S.Q i x) (S.Q j x) := by
  refine project h n ?_
  change ‖Height.h (S.L x).u ((S.L x).foot (S.X j)-(S.L x).foot (S.X i))‖ ≤ _
  rw [map_sub,Bundle.offset,Bundle.offset,sub_self,norm_zero]
  exact mul_nonneg pb.le ((norm_nonneg _).trans n)

end Span

end
end Voronoi.Paths
