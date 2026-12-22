import Voronoi.Width.Marks

/-!
# Encoding a contact position and the width in the same point
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {E : Type} [MetricSpace E] {T : R3 → E}
variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}
variable {w : Finset S.label → ℝ}

/-- The measuring map may expand transverse displacements. Along
each individual line it preserves the distances between contacts. -/
structure Gauge (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ) : Prop where
  positive : ∀ i ∈ S.M, 0 < w i
  expand : ∀ X Y, dist X Y ≤ dist (T X) (T Y)
  along : ∀ i ∈ S.M, ∀ j ∈ S.M, ∀ x ∈ i, x ∈ j →
    dist (T (S.Q i x)) (T (S.Q j x)) = dist (S.Q i x) (S.Q j x)
  spread : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, dist (T (S.Q i x)) (T (S.Q i y)) ≤ w i

theorem Gauge.sub (p : Gauge S T w) {F} (s : F ⊆ S.M) :
    Gauge (S.within F s) T w :=
  ⟨fun _ h => p.positive _ (s h),p.expand,fun _ h _ g => p.along _ (s h) _ (s g),
    fun _ h => p.spread _ (s h)⟩

def plot (T : R3 → E) (w : α → ℝ) (z : α → R3) (i : α) : E × ℝ :=
  (T (z i),w i)

def thickness (w : α → ℝ) (i : α) := w i/10

theorem plots : dist (plot T w X₀ i) (plot T w X₀ j) =
    max (dist (T (X₀ i)) (T (X₀ j))) |w i-w j| := by
  rw [← Real.dist_eq]
  rfl

theorem plot_pos : dist (T (X₀ i)) (T (X₀ j)) ≤ dist (plot T w X₀ i) (plot T w X₀ j) := by
  rw [plots]
  exact le_max_left _ _

theorem plot_d : w i-w j ≤ dist (plot T w X₀ i) (plot T w X₀ j) := by
  rw [plots]
  exact (le_abs_self _).trans (le_max_right _ _)

theorem spacing (p : Gauge S T w) (z : Finset S.label → R3) :
    Grouping.Spacing S.M (plot T w z) (thickness w) (thickness w) := by
  refine ⟨fun i hi => div_pos (p.positive i hi) (by norm_num),fun _ _ => le_rfl,?_,?_⟩
  · intro i _ j _
    unfold thickness
    linarith only [plot_d (S:=S) (T:=T) (w:=w) (X₀:=z) (i:=i) (j:=j),
      show 0 ≤ dist (plot T w z i) (plot T w z j) from dist_nonneg]
  · intro i _ j hj v e
    unfold thickness at v e ⊢
    linarith only [v,e,p.positive j hj]

def reprPt (T : R3 → E) (w : α → ℝ) (z : α → R3) (g : α → α) := plot T w z ∘ g

structure Places (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ)
    (z : Finset S.label → R3) (g : Finset S.label → Finset S.label) : Prop
    extends Gauge S T w where
  groups : Grouping.Class S.M (plot T w z) (thickness w) g
  contact : ∀ i ∈ S.M, ∃ x ∈ i, z i = S.Q i x

namespace Places
variable (a : Places S T w X₀ g₀)
include a

theorem reach (hi : i ∈ S.M) (l) (hl : l ∈ i) : dist (T (S.Q i l)) (T (X₀ i)) ≤ w i := by
  obtain ⟨x,hx,v⟩ := a.contact _ hi
  rw [v]
  exact a.spread _ hi l hl x hx

theorem leaf (hi : i ∈ S.M) :
    OneBand (S.piece (reprPt T w X₀ g₀) i).M w ∧
    ∀ j ∈ (S.piece (reprPt T w X₀ g₀) i).M, ∀ x ∈ j,
      dist (T (S.Q j x)) (T (X₀ (g₀ i))) ≤ 2*w j := by
  have pos := a.positive _ (a.groups.mem _ hi)
  refine ⟨⟨w (g₀ i),pos,?_⟩,?_⟩
  · intro j hj
    obtain ⟨h,e⟩ := (S.inside (f:=reprPt T w X₀ g₀) (i:=i) (j:=j)).mp hj
    have eq : w (g₀ j) = w (g₀ i) := congrArg Prod.snd e
    have p := a.groups.minimal j h
    have d := (plot_d (S:=S) (T:=T) (w:=w) (X₀:=X₀) (i:=j) (j:=g₀ j)).trans (a.groups.close _ h)
    unfold thickness at p d
    constructor <;> linarith only [eq,p,d,a.positive j h]
  intro j hj x hx
  obtain ⟨h,e⟩ := (S.inside (f:=reprPt T w X₀ g₀) (i:=i) (j:=j)).mp hj
  have eq : T (X₀ (g₀ j)) = T (X₀ (g₀ i)) := congrArg Prod.fst e
  rw [← eq]
  have low := (plot_pos (S:=S) (T:=T) (w:=w) (X₀:=X₀) (i:=j) (j:=g₀ j)).trans (a.groups.close _ h)
  have p := a.groups.minimal j h
  unfold thickness at p low
  linarith only [a.reach h _ hx,dist_triangle (T (S.Q j x)) (T (X₀ j)) (T (X₀ (g₀ j))),
    low,p,a.positive j h]

theorem apart (hi : i ∈ S.M) (hj : j ∈ S.M)
    (v : 0 < dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j)) :
    w i ≤ 40 * dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j) ∧
    100 * dist (plot T w X₀ i) (reprPt T w X₀ g₀ i) ≤
      dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j) := by
  have ne : g₀ i ≠ g₀ j := fun e => (dist_pos.mp v) (congrArg (plot T w X₀) e)
  obtain ⟨x,y⟩ := a.groups.apart _ hi _ hj rfl ne
  refine ⟨?_,y⟩
  unfold thickness at x
  simp only [reprPt,Function.comp_apply]
  linarith only [x]
end Places

/-- Ordinary position and diameter for the protected-contact order. -/
def place (S : Sample R3 χ) (z : Finset S.label → R3) (i : Finset S.label) : R3 × ℝ :=
  (z i,S.d i)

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

end
end Voronoi.Transverse
