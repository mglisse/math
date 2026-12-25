import Voronoi.RaySteps.Graph

/-!
# Local separation around an anchor on each edge
-/

namespace Voronoi.RadialMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}

def jump (T : Table S Z n) (Y : Z → R3) (i : Fin n) (e : Z) (a : Bool) :=
  contact T i e a-Y e

def step (T : Table S Z n) (Y : Z → R3) (i : Fin n) (e : Z) (a : Bool) :=
  ‖jump T Y i e a‖

def dir (T : Table S Z n) (Y : Z → R3) (i : Fin n) (e : Z) (a : Bool) :=
  Frame.direction (jump T Y i e a)

/-- The anchor is attached to the later edge. The earlier contact
can be at either end of any incident edge. -/
structure Moves (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (Y : Z → R3) (ε : ℝ) : Prop extends Seen T V E L where
  pos : ∀ e ∈ E, ∀ i a, 0 < step T Y i e a
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → ∀ o b, ‖contact T i e o-Y z‖ ≤ ε/16*step T Y j z b

theorem Moves.restrict (p : Moves T V E L Y ε) (s : F ⊆ E) (t : Fin b ↪o Fin n) :
    Moves (T.pick t) V F L Y ε :=
  ⟨(p.toSeen.sub s).pick t,fun _ l i => p.pos _ (s l) (t i),fun _ _ l _ u eq _ _ lt =>
    p.close _ _ (s l) _ (s u) eq _ _ (t.strictMono lt)⟩

theorem Moves.unit (p : Moves T V E L Y ε) (m : e ∈ E) (i) (a) : ‖dir T Y i e a‖ = 1 :=
  Frame.dir_unit (p.pos _ m i a)

theorem wide_bounds (p : Rays T V E L U w ε) (d₀ : Diameters T V E w ε)
    (cfg : Narrow C ε) (g : Guard.Wide C S) :
    Bounds T V E := by
  refine RaySteps.direct p.toSeen ?_
  intro a e m z l eq i j lt
  have t := p.sweep d₀ m l eq lt
  have f := mul_le_mul_of_nonneg_left t.small (zero_le_one.trans cfg.large)
  linarith only [g _ t.old,f,mul_le_mul_of_nonneg_right cfg.small t.first.pos.le,
    t.first.pos,(t.short cfg.tiny).1]

end
end Voronoi.RadialMoves
