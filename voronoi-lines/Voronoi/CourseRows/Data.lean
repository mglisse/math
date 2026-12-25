import Voronoi.CourseRows.Settings

/-!
# Using the first pair to transport distances along a star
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

structure Nearby (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → ℝ) (H : ℝ) : Prop extends Seen T V E L where
  pos : 0 < H
  near : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j o, H*dist (contact T i e false) (T.Q z o) ≤ w (T.X j e)
  other : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, H*dist (contact T j z false) (T.Q z false) ≤ w (T.X i e)
  small : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ j, H*S.d (T.C z) ≤ w (T.X j e)

namespace Nearby
variable (p : Nearby T V E L w H)
include p

theorem restrict (s : F ⊆ E) (t : Fin b ↪o Fin n) : Nearby (T.pick t) V F L w H :=
  ⟨(p.toSeen.sub s).pick t,p.pos,
    fun _ _ m _ u eq i j => p.near _ _ (s m) _ (s u) eq (t i) (t j),
    fun _ _ m _ u eq i j => p.other _ _ (s m) _ (s u) eq (t i) (t j),
    fun _ _ m _ u eq j => p.small _ _ (s m) _ (s u) eq (t j)⟩

theorem mem (m : e ∈ E) (o : Bool) : T.label e o ∈ T.C e := by
  cases o
  · exact (p.core _ m).left
  exact (p.core _ m).right

variable (f : Transverse.Gauge S φ S.d)
include f

theorem along (m : e ∈ E) (i) :
    dist (φ (contact T i e false)) (φ (T.Q e false)) =
      dist (contact T i e false) (T.Q e false) :=
  have t := p.outer _ m i
  f.along _ t.mem _ (p.core _ m).mem _ t.left (p.core _ m).left

theorem across (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) :
    dist (φ (T.Q e a)) (φ (T.Q z a)) = dist (T.Q e a) (T.Q z a) := by
  have g : T.label e a = T.label z a := p.copies.fixed a m u eq
  have r := p.mem m a
  rw [g] at r
  unfold Table.Q
  rw [g]
  exact f.along _ (p.core _ m).mem _ (p.core _ u).mem _ r (p.mem u a)

theorem side (m : e ∈ E) (o : Bool) :
    dist (φ (T.Q e false)) (φ (T.Q e o)) ≤ S.d (T.C e) :=
  f.spread _ (p.core _ m).mem _ (p.mem m _) _ (p.mem m _)

end Nearby

end
end Voronoi.CourseRows
