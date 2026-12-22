import Voronoi.Scales.Reserve

/-!
# Counting in the order of effective diameters
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem blocks (V : Motion χ) (q : ℕ) (d : Trial (χ:=χ) K c ε η J n m f) (g : Spacing K ε η M)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (steps V m) M) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  have h := fine p.setup
  refine breakup V q h.pe (h.ec.trans h.cap) g.big g.jump (fun _ m => p.pos m) size
    (Pinned S a t w ε) ?_ ?_ A
  · intro s i x y z k hit hz b l e low
    have r := p.pos e.mem
    refine p.outer_pin hit hz (by linarith only [b,low,r]) l e
      (by linarith only [low,r]) ?_
    intro u v
    linarith only [size _ e.mem _ (e.mem_of v),low,r]
  intro s U F sub gap cover
  exact d q S a t w tag axis s F p ⟨U,fun _ _ lt _ h _ l =>
    Or.inr (p.scale g (sub _ h) (sub _ l) (gap lt _ h _ l)),cover⟩

theorem gauge : Gauge S id w :=
  ⟨fun _ h => p.pos h,(ordinary S).expand,(ordinary S).along,
    fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (p.lower _ h)⟩

theorem tasks (V : Motion χ) (d : Trial (χ:=χ) K c ε η J n m f) (g : Spacing K ε η M) (q : ℕ)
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

theorem kept (V : Motion χ) (P : Angles χ) (s : Slow f) (d : Trial (χ:=χ) K c ε η J n m f)
    (g : Spacing K ε η M) : Guard.Bound (χ:=χ) (Kept K c ε η J n) := by
  refine Guard.Bound.of_feasible
    (by_width R3 V (n:=steps V m) (R:=M) (Width.band_count V P) (price_slow V s) ?_)
  rintro q S ⟨a,t,w,tag,axis,p,b⟩
  refine ⟨id,w,p.tasks V d g q ?_⟩
  rintro F h ⟨D,l,u⟩
  exact ⟨D,l,fun i m => (b _ (h m)).symm ▸ u _ m⟩

end
end Voronoi.Scales
