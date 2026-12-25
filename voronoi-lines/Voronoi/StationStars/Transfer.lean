import Voronoi.StationStars.Bridge

/-!
# Left comparisons imply right comparisons on the retained rows
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

variable {T' : Table S Z (n*9+1)}

/-- The spatial condition is always measured from the first contact.
At the second contact we will use either a direct comparison or one
recovered from the absence of a local failure. -/
structure Front (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → ℝ) (f : Frame R3) (G δ : ℝ) : Prop
    extends Seen T V E L where
  caps : Caps S f
  high : ∀ X ∈ S.M, 1000000000*S.d X ≤ w X
  short : ∀ e ∈ E, T.D e ≤ S.r (T.C e)
  cap : ∀ e ∈ E, ∀ i j, ‖normalAt T i e-normalAt T j e‖ ≤ δ
  align : ∀ e ∈ E, ‖(S.L (T.l e).2).u-(S.L (T.l e).1).u‖ ≤ δ
  near : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j o, G*dist (contact T i e false) (T.Q z o) ≤ w (T.X j e)
  band : ∀ e ∈ E, ∀ i j, i < j → S.r (T.X i e) ≤ 2*S.r (T.X j e)
  left : ∀ e ∈ E, ∀ z ∈ E, V false e = V false z → ∀ i j, i < j →
    Move S f (w (T.X i e)) (T.X i e) (T.l e).1 (T.X j z) (T.l z).1

def Right (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (w : Finset S.label → ℝ) (f : Frame R3) :=
  ∀ e ∈ E, ∀ z ∈ E, V true e = V true z → ∀ i j, i < j →
    Move S f (w (T.X i e)) (T.X i e) (T.l e).1 (T.X j z) (T.l z).1

theorem Front.select (p : Front T V E L w f G δ) (u : F ⊆ E) (t : Fin b ↪o Fin n) :
    Front (T.pick t) V F L w f G δ :=
  ⟨(p.toSeen.sub u).pick t,p.caps,p.high,fun _ l => p.short _ (u l),
    fun _ l i j => p.cap _ (u l) (t i) (t j),fun _ l => p.align _ (u l),
    fun a _ l _ h e i j => p.near a _ (u l) _ (u h) e (t i) (t j),
    fun _ l _ _ r => p.band _ (u l) _ _ (t.strictMono r),
    fun _ l _ h e _ _ r => p.left _ (u l) _ (u h) e _ _ (t.strictMono r)⟩

theorem Front.transfer (p : Front T' V E L w f G δ) (u : F ⊆ E) (q : Clear T' V F f) :
    Right (T'.pick (sample n)) V F w f := by
  intro e m z l eq i j lt
  have a := p.outer _ (u m) (Stations.Series.start i)
  have b := p.outer _ (u l) (Stations.Series.test i 7)
  have c := p.outer _ (u l) (Stations.Series.start j)
  have g : (T'.l z).2 = (T'.l e).2 := p.copies.fixed true (u l) (u m) eq.symm
  rw [g] at b c
  exact bridge p.caps a b c (p.high _ a.mem) (p.high _ b.mem)
    (p.left _ (u m) _ (u m) rfl _ _ (Stations.Series.first i))
    (p.left _ (u l) _ (u l) rfl _ _ (Stations.Series.last lt))
    (q i e m z l eq)

end
end Voronoi.StationStars
