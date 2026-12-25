import Voronoi.StarAnnuli.Cover
import Voronoi.Breadth.Order
import Voronoi.SmallTurns.Data

/-!
# Monotone turning with one contact near an initial pair
-/

namespace Voronoi.TurnStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StarAnnuli
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin n → Z → ℝ}
variable {g : ℝ} {f : Fin b → Fin n} {k' : Fin n}

def radius (T : Table S Z n) (i : Fin n) (e : Z) := S.r (T.X i e)

def shift (T : Table S Z n) (e : Z) :=
  ShiftAngles.origin S (T.C e) (T.l e).1 (T.l e).2

structure Step (g D r : ℝ) (N O : R3) (a b : ℝ) : Prop where
  move : g*D ≤ 4*r*‖N-O‖
  lo : g*‖N-O‖ ≤ a-b
  hi : a-b ≤ ‖N-O‖

/-- Only the first contact is required to remain close to the initial
pairs. The scales w can be strictly larger than the true diameters. -/
structure Run (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → ℝ) (s : Fin n → Z → ℝ) (g G δ : ℝ) : Prop
    extends Seen T V E L where
  pos : 0 < g
  high : ∀ X ∈ S.M, S.d X ≤ w X
  short : ∀ e ∈ E, ShiftAngles.chord S (T.C e) (T.l e).1 (T.l e).2 ≤ S.r (T.C e)
  cap : ∀ e ∈ E, ∀ i j, ‖normalAt T i e-normalAt T j e‖ ≤ δ
  align : ∀ e ∈ E, ‖(S.L (T.l e).2).u-(S.L (T.l e).1).u‖ ≤ δ
  near : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j o, G*dist (contact T i e false) (T.Q z o) ≤ w (T.X j e)
  step : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → ∀ i j, i < j →
    Step g (w (T.X i e)) (radius T i e)
      (normalAt T i e) (normalAt T j z) (s i e) (s j z)
  /-- If the radius falls sharply, the angle must control all the errors
  in locating the first contact relative to incident pairs. -/
  clear : ∀ e ∈ E, ∀ i j, i < j →
    radius T i e ≤ 2*radius T j e ∨
    ∀ a, ∀ z ∈ E, V a e = V a z → ∀ t o,
      dist (contact T t e false) (T.Q z o) ≤
        radius T j e * (δ*‖normalAt T i e-normalAt T j e‖)

namespace Run

variable (p : Run T V E L w s g G δ)
include p

theorem sub (b : F ⊆ E) : Run T V F L w s g G δ :=
  ⟨p.toSeen.sub b,p.pos,p.high,fun _ m => p.short _ (b m),fun _ m => p.cap _ (b m),
    fun _ m => p.align _ (b m),fun _ _ m _ u => p.near _ _ (b m) _ (b u),
    fun _ _ m _ u => p.step _ _ (b m) _ (b u),
    fun _ m i j lt => (p.clear _ (b m) i j lt).imp_right
      fun t a z u => t a z (b u)⟩

theorem scale (m : e ∈ E) (i) : 0 < w (T.X i e) :=
  have u := (p.outer _ m i).mem
  (S.positive_d _ u).trans_le (p.high _ u)

theorem rad (m : e ∈ E) (i) : 0 < radius T i e :=
  S.positive_r _ (p.outer _ m i).mem

theorem falling : Falls V E s := by
  intro a e m z u eq i j lt
  have v := p.step _ _ m _ u eq _ _ lt
  have d := pos_of_mul_pos_right ((mul_pos p.pos (p.scale m i)).trans_le v.move)
    (mul_pos (by norm_num) (p.rad m i)).le
  exact sub_pos.mp ((mul_pos p.pos d).trans_le v.lo)

end Run

structure Sizes (g G K A δ : ℝ) : Prop where
  pos : 0 < δ
  high : 2 ≤ G
  large : 1 ≤ K
  base : 4 ≤ g*G*δ
  low : A ≤ K*g
  close : 2 ≤ K*g*δ
  angle : 4 ≤ g*(K*g)*δ

end
end Voronoi.TurnStars
