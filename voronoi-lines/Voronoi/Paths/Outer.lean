import Voronoi.Paths.Tests

/-!
# The spatial order for path assignments
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}
variable {x' y' : S.label}

structure Spacing (K ε M : ℝ) : Prop where
  big : 20100 ≤ M
  jump : 40200 ≤ ε/100000*M
  high : K ≤ M

theorem spacing (K : ℝ) (pe : 0 < ε) : ∃ M, Spacing K ε M := by
  refine ⟨max 20100 (max (40200/(ε/100000)) K),le_max_left ..,?_,
    le_max_of_le_right (le_max_right ..)⟩
  exact (div_le_iff₀' (by positivity : 0 < ε/100000)).mp (le_max_of_le_right (le_max_left ..))

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem blocks (V : Motion χ) (q : ℕ) (d : Scales.Run (χ:=χ) c ε η J n m f) (g : Spacing K ε M)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (steps V m) M) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  have h := Scales.fine p.setup
  refine breakup V q h.pe (h.ec.trans h.cap) g.big g.jump (fun _ m => p.pos m) size
    (Pinned S a w ε) ?_ ?_ A
  · intro s i x y z k hit hz b l e low
    have r := p.pos e.mem
    refine p.reserve hit hz (by linarith only [b,low,r]) l e
      (by linarith only [low,r]) ?_
    intro u v
    linarith only [size _ e.mem _ (e.mem_of v),low,r]
  intro s U F sub gap cover
  refine d q S t w tag axis s _ _ F (p.outer_rules s) U ?_ cover
  intro i j lt x hx y hy
  exact (mul_le_mul_of_nonneg_right g.high (p.pos (sub i hx)).le).trans (gap lt x hx y hy).le

theorem gauge : Gauge S id w :=
  ⟨fun _ h => p.pos h,(ordinary S).expand,(ordinary S).along,
    fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (p.lower _ h)⟩

theorem tasks (V : Motion χ) (d : Scales.Run (χ:=χ) c ε η J n m f) (g : Spacing K ε M) (q : ℕ)
    {Q : Sample R3 χ → Prop} (last : ∀ F (h : F ⊆ S.M), OneBand F w → Q (S.within F h)) :
    Tasks S id w Q q (steps V m) (price V f) M := by
  refine ⟨p.gauge,?_,fun _ _ _ _ F h b _ => represents (last F h b)⟩
  intro i _ x _ F h fit A
  refine ((p.shift (S.Q i x)).sub h).blocks V q d g ?_ A
  intro j hj y hy
  change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
  rw [Bundle.translated_foot,← dist_eq_norm]
  exact fit _ hj _ hy

end Plan

def Kept (K c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ a t w, ∃ tag : Keys S n, ∃ axis, Plan S K c ε η J a t w tag axis ∧
    ∀ i ∈ S.M, S.d i = w i

theorem kept (V : Motion χ) (P : Angles χ) (s : Slow f) (d : Scales.Run (χ:=χ) c ε η J n m f)
    (g : Spacing K ε M) : Guard.Bound (χ:=χ) (Kept K c ε η J n) := by
  refine Guard.Bound.of_feasible
    (by_width R3 V (n:=steps V m) (R:=M) (Width.band_count V P) (price_slow V s) ?_)
  rintro q S ⟨a,t,w,tag,axis,p,b⟩
  refine ⟨id,w,p.tasks V d g q ?_⟩
  rintro F h ⟨D,l,u⟩
  exact ⟨D,l,fun i m => (b _ (h m)).symm ▸ u _ m⟩

end
end Voronoi.Paths
