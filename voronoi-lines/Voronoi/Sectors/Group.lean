import Voronoi.Sectors.Annuli
import Voronoi.Exposure.Bearing

/-!
# Preserving all the observations in a sector
-/

namespace Voronoi.Sectors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Polar Facing
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ} {p : Parameters R3 q} {l₁ l₂ : ℝ}

open Exposure Filter
open scoped Topology
variable {d₁ : ℕ} {S : Sample R3 (some d₁)} {F : S.label → S.label → Prop}
variable {i : Finset S.label} {x y : S.label} {Y : Layout S} {row : Rows S F n}

theorem widened {α : Type} {L : α → Site R3} {X : R3} {i j : α} (h : Reading L f.N (p.δ/2) X i j)
    (u : slope f.N X ∈ Set.Ioo r s) (mesh : ‖ray f.N X - f.T‖ < p.δ) :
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

def Kept (Y : Layout S) (p : Parameters R3 q) (f : Frame R3)
    (a b : ℝ) (i : Finset S.label) (x y : S.label) :=
  ∀ W, Window Y.1 f p a b x y (Y.2 (i,x,y,W))

theorem Sight.persists (v : Sight S p f a b i x y) :
    ∀ᶠ Y in 𝓝 (start S), Kept Y p f a b i x y :=
  eventually_all.mpr fun W => measure i x y W (P:=fun B z => Window B f p a b x y z)
    (widened (p:=p) v.sees.read v.range v.ray)

end
end Voronoi.Sectors
