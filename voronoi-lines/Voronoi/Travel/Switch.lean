import Voronoi.Travel.Stride
import Voronoi.Scales.Trials

/-!
# From the shared label to either of the two tested contacts
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Synchrony
variable {e e' : Edges F} {b₁ b₂ : Bool} {r₀ : Ribbon.Rows S F n}

/-- k is before i, l between i and j. At k,l,j use a common pair x,y.
At i only x needs to be present. -/
theorem other (w : Test S V) (x₀ : Advance S k i x b₁ K)
    (x₁ : Advance S i l x b₁ D) (y₀ : Advance S k l y b₂ K) (y₁ : Advance S l j y b₂ T)
    (d : 0 < D) (k₁ : 0 < K) (t : 0 < T)
    (iz : ‖S.Q i z-S.Q i x‖ ≤ D) (z₀ : ‖S.Q k x-S.Q k y‖ ≤ K)
    (z₁ : ‖S.Q l x-S.Q l y‖ ≤ T) :
    read V b₂ (S.Q i z) + 10000*D ≤ read V b₂ (S.Q j y) := by
  have g := x₁.forward w d
  have h := y₁.forward w t
  have e := read_near iz w b₂
  by_cases same : b₁ = b₂
  · subst b₁
    linarith only [g,h,e,d,t,read_near z₁ w b₂]
  have rev : b₁ = !b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (same rfl)
  subst b₁
  have l := x₀.forward w k₁
  rw [read_flip,read_flip] at l g
  have small := y₀.forward w k₁
  have f := read_near z₀ w b₂
  rw [norm_sub_rev] at z₁
  linarith only [e,f,g,h,l,small,d,k₁,t,read_near z₁ w b₂]

def label {α : Type} {G : α → α → Prop} (e : Edges G) (k : Bool) :=
  if k then e.val.2 else e.val.1

theorem on_edge (e : Edges F) (k : Bool) : touches (label e k) e := by
  cases k
  · exact Or.inl rfl
  exact Or.inr rfl

theorem role (z : touches x e) : ∃ k, label e k = x := by
  rcases z with rfl|rfl
  · exact ⟨false,rfl⟩
  exact ⟨true,rfl⟩

def SameSide {α : Type} (G : α → α → Prop) :=
  ∀ ⦃x : α⦄ ⦃e f : Edges G⦄, touches x e → touches x f → ∃ k, label e k = x ∧ label f k = x

theorem sameSide {a b : Fin (S.k+2)} (diff : a ≠ b) (F : S.label → S.label → Prop) :
    SameSide (S.RolesAt a b F) := by
  intro x e f p q
  rcases p with rfl|rfl <;> rcases q with u|u
  · exact ⟨false,rfl,u.symm⟩
  · exact False.elim (diff (e.property.1.symm.trans ((congrArg _ u).trans f.property.2.1)))
  · exact False.elim (diff (f.property.1.symm.trans ((congrArg _ u.symm).trans e.property.2.1)))
  exact ⟨true,rfl,u.symm⟩

structure Pace (S : Sample R3 χ) (T : ℝ) (i j : Finset S.label) : Prop where
  compare : ∀ x ∈ i, x ∈ j → Visit S T i j x

structure SetUp (S : Sample R3 χ) (signs : Bool → Bool) (F : S.label → S.label → Prop)
    (r₀ : Ribbon.Rows S F n) (size : Fin n → Edges F → ℝ) : Prop where
  same : SameSide F
  hit : ∀ t e, S.Hit (r₀ t e) e.val.1 e.val.2
  pos : ∀ t e, 0 < size t e
  range : ∀ t e b c, ‖S.Q (r₀ t e) (label e b)-S.Q (r₀ t e) (label e c)‖ ≤ size t e
  gap : ∀ ⦃t u⦄, t < u → ∀ e f b, touches (label e b) f →
    Advance S (r₀ t e) (r₀ u f) (label e b) (signs b) (size t e)

def spot (S : Sample R3 χ) {F : S.label → S.label → Prop} (r₀ : Ribbon.Rows S F n) (i : Fin n) (e : Edges F) (b : Bool) :=
  S.Q (r₀ i e) (label e b)

theorem SetUp.local_order {size : Fin n → Edges F → ℝ} (p : SetUp S signs F r₀ size) (w : Test S V)
    {a b c d : Fin n} (l : a < b) (m : b < c) (h : c < d)
    (u : touches x e) (v : touches x e') (z : Bool) :
    read V (signs z) (spot S r₀ b e z) + 10000*size b e ≤
      read V (signs z) (spot S r₀ d e' z) := by
  obtain ⟨g,f,r⟩ := p.same u v
  have x₀ := p.gap l e' e g (r.symm ▸ u)
  have x₁ := p.gap m e e' g (f.symm ▸ v)
  rw [r] at x₀
  rw [f] at x₁
  refine other w x₀ x₁ (p.gap (l.trans m) e' e' z (on_edge e' z))
    (p.gap h e' e' z (on_edge e' z)) (p.pos _ _) (p.pos _ _) (p.pos _ _) ?_ ?_ ?_
  · rw [← f]
    exact p.range _ _ _ _
  · rw [← r]
    exact p.range _ _ _ _
  rw [← r]
  exact p.range _ _ _ _

end
end Voronoi.Travel
