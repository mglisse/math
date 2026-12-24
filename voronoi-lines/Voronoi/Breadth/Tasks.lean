import Voronoi.Breadth.Radius

/-!
# The spatial reduction at an effective diameter
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {φ : Scale}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Ribbon (Schedule Cover bounded_colors)
variable {m l₀' : ℕ}

theorem Course.gauge (p : Course S c ε η J w tag val φ) : Gauge S φ w :=
  ⟨fun _ h => p.pos h,p.metric.expand,p.metric.along,
    fun _ h _ a _ b => (p.metric.spread _ h _ a _ b).trans (p.lower _ h)⟩

theorem Course.tasks (p : Course S c ε η J w tag val φ)
    (V : Motion χ) (t : Trial (χ:=χ) c ε η J n m f) (q : ℕ) {Q : Sample R3 χ → Prop}
    (last : ∀ F (a : F ⊆ S.M), OneBand F w → Q (S.within F a)) :
    Tasks S φ w Q q (steps V m) (price V f) (20100/η) := by
  refine ⟨p.gauge,?_,fun _ _ _ _ F h b _ => represents (last F h b)⟩
  intro i _ x _ F h fit A
  refine blocks V q t ((p.shift (S.Q i x)).sub h) (mul_div_cancel₀ _ p.setup.ph.ne').ge ?_ A
  intro j hj y hy
  change dist (φ ((S.inUnits (S.Q i x) one_pos).Q j y)) (φ 0) ≤ _
  rw [Bundle.translated_foot,p.invariant.zero]
  exact fit _ hj _ hy

def Original (c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ w, ∃ tag : Keys S n, ∃ val φ, Course S c ε η J w tag val φ ∧ ∀ i ∈ S.M, S.d i = w i

theorem original {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (s : Agreement.Bound j₀ f) (t : Trial (χ:=χ) c ε η J n m f) :
    Guard.Bound (χ:=χ) (Original c ε η J n) (Agreement.Bound j₀) := by
  refine Guard.Bound.from_feasible
    (by_width_cost (R3 × R3) V pv (n:=steps V m) (R:=20100/η) (Width.band_cost V P pv pz) (price_at V pv s) ?_)
  rintro q S ⟨w,tag,val,φ,p,g⟩
  refine ⟨φ,w,p.tasks V t q ?_⟩
  rintro F h ⟨d,l,b⟩
  refine ⟨d,l,?_⟩
  intro i m
  exact (g i (h m)).symm ▸ b i m

end
end Voronoi.Breadth
