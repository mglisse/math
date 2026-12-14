import Voronoi.Exposure.PassageHorizontal

/-!
# Leaving room to move each chosen pair
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

def lo (L : Fin b → ℝ) (t : Fin b) := (L t)^2/2
def hi (R : Fin b → ℝ) (t : Fin b) := 2*(R t)^2

theorem gaps (v : Scales L R) ⦃t u⦄ (e : t < u) : hi R t < lo L u := by
  have g : 2*R t < L u := by linarith only [v.large t,v.gaps e]
  have z := pow_lt_pow_left₀ g (mul_nonneg (by norm_num) (v.large t).le) (by decide : 2 ≠ 0)
  unfold hi lo
  linarith only [z]

variable {σ : Bool} {N : Site R3}

theorem within_band (v : Scales L R) (off : 100*‖N.p‖ < L t)
    (w : side σ (N.station X)) (r : ‖N.foot X‖ ∈ Icc (L t) (R t)) :
    Within σ (lo L t) (hi R t) N X := by
  refine ⟨w,?_,?_,?_⟩
  · intro e
    have q := r.1
    rw [Site.foot,e,Site.atStation,zero_smul,add_zero] at q
    linarith only [q,off,norm_nonneg N.p]
  · unfold lo
    linarith only [pow_le_pow_left₀ (v.pos _).le r.1 2,pow_pos (v.pos t) 2]
  · unfold hi
    linarith only [pow_le_pow_left₀ (norm_nonneg _) r.2 2,pow_pos (v.large t) 2]

def Between (B R : Fin b → ℝ) := ∀ t, B t ∈ Ioo (2*R t) (3*R t)

theorem increasing (v : Scales L R) (h : Between B R) : StrictMono B := by
  intro t u e
  linarith only [(h t).2,(h u).1,v.large t,v.gaps e,v.cap u]

theorem flight_at (v : Scales L R) (h : Between B R) (unit : ‖U‖ = 1)
    (p : PointsTo U (aimed σ N)) (off : 100*‖N.p‖ < L t)
    (w : side σ (N.station X)) (r : ‖N.foot X‖ ∈ Icc (L t) (R t)) :
    Track U B N t X := by
  refine ⟨LinearSlice.up p,(v.before unit (pow_le_pow_left₀ (norm_nonneg _) r.2 2)).trans
    (h t).1,?_⟩
  intro z l
  have g := Scales.above unit p w off (pow_le_pow_left₀ (v.pos _).le r.1 2)
  linarith only [g,(h z).2,v.large z,v.gaps l]

def Observation (S : Sample R3 (some d)) (s : S.label → Bool)
    (i j : S.label) (l u : ℝ) :=
  ∃ W, S.Hit W i j ∧ Band S W i j l u ∧
    side (s i) ((S.L i).station (S.X W)) ∧ side (s j) ((S.L j).station (S.X W))

structure Range (S : Sample R3 (some d)) (s : S.label → Bool)
    (L R : Fin b → ℝ) (i j : S.label) : Prop where
  a : ∀ t, 100*‖(S.L i).p‖ < L t
  b : ∀ t, 100*‖(S.L j).p‖ < L t
  obs : ∀ t, Observation S s i j (L t) (R t)

theorem Range.both (w : Range S s L R i j) (v : Scales L R) (h : Between B R)
    (unit : ‖U‖ = 1) (x : PointsTo U (aimed (s i) (S.L i)))
    (y : PointsTo U (aimed (s j) (S.L j))) (t : Fin b) :
    ∃ W, Both S U s (lo L) (hi R) B i j t W := by
  obtain ⟨W,a,u,p,q⟩ := w.obs t
  have l := u i (.inl rfl)
  have r := u j (.inr rfl)
  exact ⟨W,⟨a,within_band v (w.a t) p l,within_band v (w.b t) q r⟩,
    flight_at v h unit x (w.a t) p l,flight_at v h unit y (w.b t) q r⟩

theorem Range.straddles (w : Range S s L R i j) (v : Scales L R)
    (unit : ‖U‖ = 1) (x : PointsTo U (aimed (s i) (S.L i)))
    (y : PointsTo (-U) (aimed (s j) (S.L j))) (t : Fin b) :
    ∃ W, Across S ⟨U,0⟩ s i j W (lo L t) (hi R t) := by
  obtain ⟨W,a,u,p,q⟩ := w.obs t
  have l := u i (.inl rfl)
  have r := u j (.inr rfl)
  have z := Scales.above unit x p (w.a t) (pow_le_pow_left₀ (v.pos _).le l.1 2)
  have e := Scales.above ((norm_neg _).trans unit) y q (w.b t)
    (pow_le_pow_left₀ (v.pos _).le r.1 2)
  rw [inner_neg_right] at e
  exact ⟨W,⟨a,within_band v (w.a t) p l,within_band v (w.b t) q r⟩,
    show 0 < inner ℝ ((S.L i).foot (S.X W)) U from by linarith only [z,v.pos t],
    show inner ℝ ((S.L j).foot (S.X W)) U < 0 from by linarith only [e,v.pos t]⟩

end Flow

end
end Voronoi.Exposure
