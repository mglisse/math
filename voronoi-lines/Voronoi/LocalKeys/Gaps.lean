import Voronoi.LocalKeys.Rows

/-!
# Measure distances from the core of each edge
-/

namespace Voronoi.LocalKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}

variable [MetricSpace U]

def Rows.rad (T : Rows α Z n) (p : Finset α → U) (e : Z) (i : Fin n) :=
  dist (p (T.X i e)) (p (T.C e))

/-- Each observation has its own distance. Separation is required
only across a star and only between distinct rows. -/
structure Gaps (M : Finset (Finset α)) (p : Finset α → U) (T : Rows α Z n)
    (V : Bool → Z → β) (E : Finset Z) (L : ℕ) (K : ℝ) : Prop extends Marked M T V E L where
  pos : ∀ e ∈ E, ∀ i, 0 < T.rad p e i
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i, K*dist (p (T.C e)) (p (T.C z)) ≤ T.rad p e i
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → K*T.rad p e i ≤ T.rad p z j

namespace Gaps

variable (r : Gaps M p T V E L K)
include r

theorem sub (s : F ⊆ E) : Gaps M p T V F L K :=
  ⟨r.toMarked.sub s,fun _ l => r.pos _ (s l),
    fun _ _ l _ m => r.close _ _ (s l) _ (s m),fun _ _ l _ m => r.later _ _ (s l) _ (s m)⟩

theorem pick (f : Fin m ↪o Fin n) : Gaps M p (T.pick f) V E L K :=
  ⟨r.toMarked.pick f,fun _ l i => r.pos _ l (f i),fun _ _ l _ m eq i => r.close _ _ l _ m eq (f i),
    fun _ _ l _ m eq _ _ lt => r.later _ _ l _ m eq _ _ (f.strictMono lt)⟩

theorem weaken (s : G ≤ K) : Gaps M p T V E L G :=
  ⟨r.toMarked,r.pos,
    fun _ _ l _ m eq i =>
      (mul_le_mul_of_nonneg_right s dist_nonneg).trans (r.close _ _ l _ m eq i),
    fun _ _ l _ m eq i j lt =>
      (mul_le_mul_of_nonneg_right s (r.pos _ l i).le).trans (r.later _ _ l _ m eq i j lt)⟩

theorem enlarge (s : M ⊆ N) : Gaps N p T V E L K :=
  ⟨r.toMarked.enlarge s,r.pos,r.close,r.later⟩

end Gaps

end
end Voronoi.LocalKeys
