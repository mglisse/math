import Voronoi.RadialKeys.Round

/-!
# Rapidly increasing diameters based at nearby points
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

/-- A common origin is only needed within a star. The original
mark on an edge remains available, for example to fix a bisector. -/
structure Series (T : CoreTable.Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ) : Prop extends Seen T V E L where
  high : ∀ i ∈ S.M, S.d i ≤ w i
  start : ∀ e ∈ E, ∀ i, ∀ x ∈ T.C e, G*‖S.Q (T.C e) x-Y e‖ ≤ w (T.X i e)
  near : ∀ e ∈ E, ∀ i, ∀ x ∈ T.X i e, ‖S.Q (T.X i e) x-Y e‖ ≤ 201*w (T.X i e)
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i, G*‖Y e-Y z‖ ≤ w (T.X i e)
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → G*w (T.X i e) ≤ w (T.X j z)

namespace Series
variable (r : Series T' V E L w Y G)
include r

theorem pos (m : e ∈ E) (i) : 0 < w (T'.X i e) :=
  have u := (r.outer _ m i).mem
  (S.positive_d _ u).trans_le (r.high _ u)

theorem restrict (s : F ⊆ E) (t : Fin b ↪o Fin n) : Series (T'.pick t) V F L w Y G :=
  ⟨(r.toSeen.sub s).pick t,r.high,fun _ l i => r.start _ (s l) (t i),
    fun _ l i => r.near _ (s l) (t i),fun _ _ l _ m eq i => r.close _ _ (s l) _ (s m) eq (t i),
    fun _ _ l _ m eq _ _ lt => r.later _ _ (s l) _ (s m) eq _ _ (t.strictMono lt)⟩

theorem weaken (h : K ≤ G) : Series T' V E L w Y K :=
  ⟨r.toSeen,r.high,fun _ l _ _ m => (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (r.start _ l _ _ m),r.near,
    fun _ _ l _ m eq i => (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      (r.close _ _ l _ m eq i),fun _ _ l _ m eq _ _ lt =>
        (mul_le_mul_of_nonneg_right h (r.pos l _).le).trans (r.later _ _ l _ m eq _ _ lt)⟩

end Series

end
end Voronoi.RadialKeys
