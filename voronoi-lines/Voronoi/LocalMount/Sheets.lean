import Voronoi.LocalKeys.Pieces
import Voronoi.Mount.Build
import Voronoi.LongCore.Marks

/-!
# The annulus test for a combined position
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}

/-- Times are indexed in the original sample, including after restriction
to a group where some of those times no longer occur. -/
structure Sheet (S : Sample R3 (some d)) (Z : Type) (n : ℕ) where
  f : Z → Edge S
  C : Z → Time S
  X : Fin n → Z → Time S

variable {A : Sheet S Z n}

namespace Sheet
variable (A : Sheet S Z n)

def l := labels ∘ A.f
def place (p : Base S U) (e : Z) (a : Bool) := p.place (site (A.f e) a)
def rad (p : Base S U) (e : Z) (i : Fin n) (a : Bool) :=
  dist (A.place p e a (A.X i e)) (A.place p e a (A.C e))
def pick (t : Fin b ↪o Fin n) : Sheet S Z b := ⟨A.f,A.C,fun i => A.X (t i)⟩
def data : Rows S.label Z n := ⟨A.l,mark S ∘ A.C,fun i => mark S ∘ A.X i⟩

end Sheet

structure Ordered (p : Base S U) (A : Sheet S Z n) (V : Bool → Z → β)
    (E : Finset Z) (L : ℕ) (K : ℝ) : Prop where
  copies : Bounded V A.l E L
  core : ∀ e ∈ E, A.C e ∈ pairs S (A.l e)
  step : ∀ e ∈ E, ∀ i, A.X i e ∈ pairs S (A.l e)
  pos : ∀ e ∈ E, ∀ i a, 0 < A.rad p e i a
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i o, K*dist (A.place p e a (A.C e)) (A.place p z a (A.C z)) ≤ A.rad p e i o
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → ∀ u v, 3*K*A.rad p e i u ≤ A.rad p z j v

namespace Ordered
variable (r : Ordered p A V E L K)
include r

theorem sub (s : F ⊆ E) : Ordered p A V F L K :=
  ⟨r.copies.sub s,fun _ l => r.core _ (s l),fun _ l => r.step _ (s l),
    fun _ l => r.pos _ (s l),fun _ _ l _ m => r.close _ _ (s l) _ (s m),
    fun _ _ l _ m => r.later _ _ (s l) _ (s m)⟩

theorem pick (t : Fin b ↪o Fin n) : Ordered p (A.pick t) V E L K :=
  ⟨r.copies,r.core,fun _ l i => r.step _ l (t i),fun _ l i => r.pos _ l (t i),
    fun _ _ l _ m eq i => r.close _ _ l _ m eq (t i),
    fun _ _ l _ m eq _ _ lt => r.later _ _ l _ m eq _ _ (t.strictMono lt)⟩

end Ordered

end
end Voronoi.LocalMount
