import Voronoi.StarTurns.Root

/-!
# Distances from each pinned contact to nearby anchors
-/

namespace Voronoi.StarTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows StationBands StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {a₀ w : Finset S.label → ℝ} {f : Frame R3} {code : Finset S.label → S.label → Bool}
variable {τ : Bool} {T₀ : Table S Z (ShortCore.span b 5)} {t₀ : Fin b ↪o Fin (ShortCore.span b 5)}

structure Trace (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (Y : Z → R3) (c H : ℝ) : Prop extends Series T V E L S.d Y H where
  big : 10000000 ≤ H
  margin : 2000 ≤ c*H
  pin : StarSelect.Pin T E Y H
  rise : StarSelect.Rise T V E
  chord : ∀ e ∈ E, ∀ i, 5*c*S.d (T.X i e) ≤ len T i e
  short : ∀ e ∈ E, T.D e ≤ S.r (T.C e)

theorem trace (p : Series T V E L S.d Y H) (u : StarSelect.Pin T E Y H)
    (r : StarSelect.Ready T E c B ε) (t : StarSelect.Rise T V E)
    (a : 0 < ε) (f : ∀ i ∈ S.M, 201*S.d i < S.r i) (h : 10000000 ≤ H) (v : 2000 ≤ c*H) :
    Trace T V E L Y c H := by
  refine ⟨p,h,v,u,t,?_,?_⟩
  · intro e m i
    rw [len,dist_comm]
    exact StarSelect.length r a m (p.outer _ m i)
  intro e m
  have b := p.core _ m
  rw [Table.D,ShiftAngles.chord,dist_eq_norm]
  exact (Aspect.span b.mem b.right b.left).trans
    (by linarith only [f _ b.mem,S.positive_d _ b.mem])

namespace Trace
variable (p : Trace T V E L Y c H)
include p

theorem narrow : 2 ≤ H := by linarith only [p.big]

theorem height : 0 < H := by linarith only [p.big]

theorem positive : 0 < c := pos_of_mul_pos_left
  (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2000) p.margin) p.height.le

theorem at_pin (m : e ∈ E) (i j) :
    H*dist (contact T i e false) (Y e) ≤ S.d (T.X j e) := by
  rw [dist_eq_norm]
  exact p.pin _ m i j

theorem at_core (m : e ∈ E) (j o) :
    H*dist (T.Q e o) (Y e) ≤ S.d (T.X j e) := by
  rw [dist_eq_norm]
  cases o
  · exact p.start _ m j _ (p.core _ m).left
  exact p.start _ m j _ (p.core _ m).right

end Trace

end
end Voronoi.StarTurns
