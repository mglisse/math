import Voronoi.Exposure.Loss
import Voronoi.Exponent.PolarScales

/-!
# Preserving measured angular windows for every test
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Polar

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {f : Frame R3} {p : Parameters R3 1}

theorem continuous_measure (W : Finset S.label) (i j : S.label) (V : Finset S.label) :
    Continuous (fun Y : Layout S => (Y.1,Y.2 (W,i,j,V))) := by fun_prop

theorem measure (W : Finset S.label) (i j : S.label) (V : Finset S.label)
    {P : (S.label → Site R3) → R3 → Prop}
    (h : ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W), P z.1 z.2) :
    ∀ᶠ Y in 𝓝 (start S), P Y.1 (Y.2 (W,i,j,V)) :=
  ((continuous_measure W i j V).continuousAt (x:=start S)).eventually h

section
variable {i j : α}

theorem lasts {X : R3} (h : Reading L f.N (p.δ/2) X i j)
    (u : slope f.N X ∈ Ioo r s) (mesh : ‖ray f.N X - f.T‖ < p.δ) :
    ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,X), Window q.1 f p r s i j q.2 := by
  have g : 0 < ‖Height.h f.N X‖ := (div_pos_iff_of_pos_right h.height).mp h.pos
  have cz : ContinuousAt (fun q : (α → Site R3) × R3 => Height.z f.N q.2) (L,X) := by fun_prop
  have ch : ContinuousAt (fun q : (α → Site R3) × R3 => Height.h f.N q.2) (L,X) :=
    by fun_prop
  have cb : ContinuousAt (fun q : (α → Site R3) × R3 => slope f.N q.2) (L,X) :=
    ch.norm.div cz h.height.ne'
  have cr : ContinuousAt (fun q : (α → Site R3) × R3 => ‖ray f.N q.2 - f.T‖) (L,X) :=
    ((ch.norm.inv₀ g.ne').smul ch |>.sub continuousAt_const).norm
  have foot (k : α) (e : k = i ∨ k = j) :
      ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,X),
        ‖(q.1 k).foot q.2‖ < p.δ*‖Height.h f.N q.2‖ := by
    have d : ContinuousAt (fun q : (α → Site R3) × R3 => ‖(q.1 k).foot q.2‖) (L,X) := by
      unfold Site.foot Site.atStation Site.station
      fun_prop
    exact d.eventually_lt (continuousAt_const.mul ch.norm)
      ((h.small k e).trans_lt (mul_lt_mul_of_pos_right (half_lt_self p.pos) g))
  filter_upwards [cz.eventually_const_lt h.height, cb.eventually_const_lt h.pos,
    cb.eventually_lt_const (h.cap.trans_lt (half_lt_self p.pos)),
    cb.eventually_const_lt u.1,cb.eventually_lt_const u.2,cr.eventually_lt_const mesh,
    foot i (.inl rfl),foot j (.inr rfl)] with q a b c l r d e v
  refine ⟨⟨a,b,c.le,?_⟩,⟨l.le,r.le⟩,d⟩
  rintro k (rfl|rfl)
  · exact e.le
  · exact v.le

end


/-- The measured point may depend on the test. The step to which it
belongs is determined solely by the original record. -/
def Tracked (Y : Layout S) (f : Frame R3) (p : Parameters R3 1)
    (r s : ℝ) (i j : S.label) : Prop :=
  ∃ W, S.Hit W i j ∧ β S f.N W ∈ Icc r s ∧
    ∀ V, Window Y.1 f p r s i j (Y.2 (W,i,j,V))

theorem tracked (f : Frame R3) (p : Parameters R3 1) (r s : ℝ) (i j : S.label) :
    ∀ᶠ Y in 𝓝 (start S), ∀ W, Witness S f.N (p.δ/2) W i j →
      β S f.N W ∈ Ioo r s → ‖ray f.N (S.X W)-f.T‖ < p.δ → Tracked Y f p r s i j := by
  apply eventually_all.mpr
  intro W
  by_cases a : Witness S f.N (p.δ/2) W i j ∧ β S f.N W ∈ Ioo r s ∧
      ‖ray f.N (S.X W)-f.T‖ < p.δ
  · obtain ⟨w,u,g⟩ := a
    have d : ∀ᶠ Y in 𝓝 (start S), ∀ V, Window Y.1 f p r s i j (Y.2 (W,i,j,V)) :=
      eventually_all.mpr fun V => measure W i j V (P:=fun B x => Window B f p r s i j x)
        (lasts (p:=p) w.read u g)
    filter_upwards [d] with Y q _ _ _
    exact ⟨W,w.hit,Ioo_subset_Icc_self u,q⟩
  · exact Eventually.of_forall fun _ w u g => (a ⟨w,u,g⟩).elim

theorem flip_window {D : α → Site R3} {i j : α} (g : Window D f p r s i j x) :
    Window D f p r s j i x :=
  ⟨⟨g.1.height,g.1.pos,g.1.cap,fun _ e => g.1.small _ e.symm⟩,g.2⟩

end
end Voronoi.Exposure
