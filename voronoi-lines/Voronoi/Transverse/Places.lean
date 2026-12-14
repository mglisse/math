import Voronoi.Width.Marks

/-!
# Encoding a contact position and the diameter in the same point
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

def place (S : Sample R3) (z : Finset S.label → R3) (i : Finset S.label) : R3 × ℝ :=
  (z i,S.d i)

def thickness (S : Sample R3) (i : Finset S.label) := S.d i/10

variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}

theorem places : dist (place S X₀ i) (place S X₀ j) =
    max (dist (X₀ i) (X₀ j)) |S.d i-S.d j| := by
  rw [← Real.dist_eq]
  rfl

theorem limit_pos : dist (X₀ i) (X₀ j) ≤ dist (place S X₀ i) (place S X₀ j) := by
  rw [places]
  exact le_max_left _ _

theorem limit_d : S.d i-S.d j ≤ dist (place S X₀ i) (place S X₀ j) := by
  rw [places]
  exact (le_abs_self _).trans (le_max_right _ _)

theorem spacing (S : Sample R3) (z : Finset S.label → R3) :
    Grouping.Spacing S.M (place S z) (thickness S) (thickness S) := by
  refine ⟨fun i hi => div_pos (S.positive_d i hi) (by norm_num),fun _ _ => le_rfl,?_,?_⟩
  · intro i _ j _
    unfold thickness
    linarith only [limit_d (S:=S) (X₀:=z) (i:=i) (j:=j),
      show 0 ≤ dist (place S z i) (place S z j) from dist_nonneg]
  · intro i _ j hj w e
    unfold thickness at w e ⊢
    linarith only [w,e,S.positive_d j hj]

def reprPt (S : Sample R3) (z : Finset S.label → R3) (g : Finset S.label → Finset S.label) :=
  place S z ∘ g

structure Places (S : Sample R3) (z : Finset S.label → R3)
    (g : Finset S.label → Finset S.label) : Prop where
  groups : Grouping.Class S.M (place S z) (thickness S) g
  spread : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) (z i) ≤ S.d i

namespace Places
variable (a : Places S X₀ g₀)
include a

theorem leaf (hi : i ∈ S.M) :
    OneBand (S.piece (reprPt S X₀ g₀) i).M S.d := by
  refine ⟨S.d (g₀ i),S.positive_d _ (a.groups.mem _ hi),?_⟩
  intro j hj
  obtain ⟨h,e⟩ := (S.inside (f:=reprPt S X₀ g₀) (i:=i) (j:=j)).mp hj
  have eq : S.d (g₀ j) = S.d (g₀ i) := congrArg Prod.snd e
  have p := a.groups.minimal j h
  have d := (limit_d (S:=S) (X₀:=X₀) (i:=j) (j:=g₀ j)).trans (a.groups.close _ h)
  unfold thickness at p d
  constructor <;> linarith only [eq,p,d,S.positive_d j h]

theorem apart (hi : i ∈ S.M) (hj : j ∈ S.M)
    (v : 0 < dist (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j)) :
    S.d i ≤ 40 * dist (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j) ∧
    100 * dist (place S X₀ i) (reprPt S X₀ g₀ i) ≤
      dist (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j) := by
  have ne : g₀ i ≠ g₀ j := fun e => (dist_pos.mp v) (congrArg (place S X₀) e)
  obtain ⟨x,y⟩ := a.groups.apart _ hi _ hj rfl ne
  refine ⟨?_,y⟩
  unfold thickness at x
  simp only [reprPt,Function.comp_apply]
  linarith only [x]
end Places

end
end Voronoi.Transverse
