import Voronoi.CourseRows.Measure

/-!
# Reading the course on incident edges
-/

namespace Voronoi.CourseRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Breadth
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

def Spaced (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (w : Finset S.label → ℝ) (η R : ℝ) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → ∀ i j, i < j →
    R*S.r (T.X i e) ≤ S.r (T.X j z) ∨ 16384*w (T.X i e) < η*w (T.X j z)

def code (T : Table S Z n) (tag : Breadth.Keys S q) (e : Z) (i : Fin n) :=
  tag (T.X i e) (T.l e).1

def read (T : Table S Z n) (val : Value S) (i : Fin n) (e : Z) :=
  val (T.X i e) (T.l e).1

theorem reach (cfg : Plan d b J c ε η R H) (p : Nearby T V E L w H)
    (r : Course S c ε η R w tag val φ)
    (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i j) :
    dist (φ (contact T j z false)) (φ (contact T i e false)) ≤ 2*ε*w (T.X i e) := by
  rw [dist_comm]
  apply le_of_mul_le_mul_left _ p.pos
  have v := r.pos (p.outer _ m i).mem
  linarith only [v,p.measure r.metric m u eq i j,mul_le_mul_of_nonneg_right cfg.use v.le]

theorem run (cfg : Plan d b J c ε η R H) (p : Nearby T V E L w H)
    (r : Course S c ε η R w tag val φ) (tall : ∀ i ∈ S.M, S.d i ≤ S.r i)
    (s : Spaced T V E w η R) (single : ∀ e ∈ E, ∀ i, code T tag e i = j₀) :
    TurnStars.Run T V E L w (read T val) c H c := by
  refine ⟨p.toSeen,cfg.setup.pos,r.lower,?_,?_,?_,p.near,?_,?_⟩
  · intro e m
    have y := p.core _ m
    exact ((S.s.mark _ y.mem).spread _ y.left _ y.right).trans (tall _ y.mem)
  · intro e m i j
    have x := p.outer _ m i
    have y := p.outer _ m j
    exact r.cap _ x.mem _ x.left _ y.mem _ y.left
  · intro e m
    have x := p.core _ m
    exact r.aligned _ x.mem _ x.right _ x.mem _ x.left
  · intro a e m z u h i j l
    have x := p.outer _ m i
    have y := p.outer _ u j
    have pair := r.turn _ x.mem _ x.left _ y.mem _ y.left
      ((single _ m i).trans (single _ u j).symm)
      (reach cfg p r m u h i j) (reach cfg p r u m h.symm j i) (s _ _ m _ u h _ _ l)
    exact ⟨pair.move,pair.lo,pair.hi⟩
  intro e m i j l
  have x := p.outer _ m i
  have t := p.outer _ m j
  have own := r.turn _ x.mem _ x.left _ t.mem _ t.left
    ((single _ m i).trans (single _ m j).symm)
    (reach cfg p r (a:=false) m m rfl i j) (reach cfg p r (a:=false) m m rfl j i)
    (s false _ m _ m rfl _ _ l)
  exact Or.inl own.band

end
end Voronoi.CourseRows
