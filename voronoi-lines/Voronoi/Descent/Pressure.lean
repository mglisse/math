import Voronoi.Descent.Count
import Voronoi.Flight.Count

/-!
# A small displacement and turn force a signed return after a drop
-/

namespace Voronoi.Descent

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

/-- Change at a line in length units of the smaller sphere. -/
def change (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) :=
  max (dist (S.Q i x) (S.Q j x)) (S.r i * dist (normal S i x) (normal S j x))

/-- After a drop check only the very local returns at a still larger radius. -/
def Quiet (K : ℝ) (S : Sample R3 χ) :=
  ∀ k i, Drop S K k i → ∀ x ∈ i, ∀ j ∈ S.M, x ∈ j → K*S.r i ≤ S.r j →
    K*dist (S.Q i x) (S.Q j x) ≤ S.d k → K*change S i j x ≤ S.r i →
    ∀ y ∈ i, ∀ z ∈ i, 10000000*change S i j x*Flight.width S i y z ≤ S.d i^2

theorem Drop.full (sub : I ⊆ S.M) (h : Drop (S.within I sub) K k i) : Drop S K k i :=
  ⟨sub h.old,sub h.new,h.rise,h.fall,h.close⟩

theorem Drop.face (N) (h : Drop (Bundle.orient S N) K k i) : Drop S K k i := by
  obtain ⟨z,l,x,u,d⟩ := h.close
  rw [Bundle.orient_Q,Bundle.orient_Q] at d
  exact ⟨h.old,h.new,h.rise,h.fall,z,l,x,u,d⟩

theorem change_face (S : Sample R3 χ) (N i j x) :
    change (Bundle.orient S N) i j x = change S i j x := by
  have e (i) : normal (Bundle.orient S N) i x = normal S i x := by
    change (S.r i)⁻¹ • (S.X i-(Bundle.orient S N).Q i x) = _
    rw [Bundle.orient_Q]
    rfl
  unfold change
  rw [e,e,Bundle.orient_Q,Bundle.orient_Q]
  rfl

theorem stable (K : ℝ) : Flight.Stable (χ:=χ) (Quiet K) := by
  constructor
  · intro S h I sub k i g x b j m
    exact h _ _ (Drop.full sub g) _ b _ (sub m)
  intro S h N k i g x b j m l r d a y e z f
  rw [Bundle.orient_Q,Bundle.orient_Q] at d
  rw [change_face] at a
  have t : Flight.width (Bundle.orient S N) i y z = Flight.width S i y z := by
    rw [Flight.width_eq,Flight.width_eq,Bundle.orient_Q]
    change ‖((S.L y).face N).residual (S.Q i z)‖ = _
    rw [Site.residual,((S.L y).face_same N).foot]
    rfl
  rw [t,change_face]
  exact h _ _ (Drop.face N g) _ b _ m l r d a _ e _ f

theorem visit (v : Group S c J a t) (h : Quiet K S) (g : Drop S K k i)
    (b : x ∈ i) (m : j ∈ S.M) (l : x ∈ j) (r : K*S.r i ≤ S.r j)
    (d : K*dist (S.Q i x) (S.Q j x) ≤ S.d k) (s : K*change S i j x ≤ S.r i)
    (pk : 10000000000000000 ≤ K) :
    Visit S (t i/8192) i j x := by
  obtain ⟨y,e,z,f,w⟩ := (v.band _ g.new).1
  have u := h _ _ g _ b _ m l r d s _ e _ f
  rw [Flight.width_eq] at u
  rw [one_mul] at w
  have nonneg : 0 ≤ change S i j x := le_max_of_le_left dist_nonneg
  have bound : 10000000*change S i j x ≤ t i := by
    apply le_of_mul_le_mul_right _ (mul_pos (v.pa _ g.new) (S.positive_d _ g.new))
    rw [← mul_assoc (t i),← v.size _ g.new,← sq]
    exact (mul_le_mul_of_nonneg_left w (by positivity)).trans u
  refine ⟨g.new,m,b,l,(mul_le_mul_of_nonneg_right pk (S.positive_r _ g.new).le).trans r,?_,?_⟩
  · have a : S.r i * dist (normal S i x) (normal S j x) ≤ change S i j x := le_max_right ..
    rw [dist_eq_norm] at a
    linarith only [a,bound,nonneg]
  have a : dist (S.Q i x) (S.Q j x) ≤ change S i j x := le_max_left ..
  rw [dist_comm,dist_eq_norm] at a
  linarith only [a,bound,nonneg]

end
end Voronoi.Descent
