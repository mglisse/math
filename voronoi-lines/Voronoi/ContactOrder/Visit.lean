import Voronoi.ContactOrder.Display

/-!
# Strict queries for the small-label comparison lemma
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open NearFoot
open Exposure Filter
open scoped Topology
variable {τ : ℝ}
variable {v : Street P H F L η c f o g G ξ ω τ ρ ζ}

namespace Display
open Street
variable (a : Display v m)

def visit : Visit a.graph (rootNode _ g.N a.A) a.A (P.D f) ρ ζ where
  pd := v.pd
  pos := v.acc.pr
  tiny := v.acc.small
  pz := v.acc.pz
  core := rfl
  cap k := (v.scene.long _ v.scene.root (a.t k.succ)).trans
    (mul_le_mul_of_nonneg_right v.cap v.pd.le)
  scale j := P.D (v.anchor j)
  scale_min j := v.far (member j)
  ref j := P.Q (v.anchor j) (!o)-P.Q f o
  start i := a.query 0 i-P.Q f o
  inside i := by
    change ‖Height.h g.N (_-_)-0‖ ≤ 4*P.A.hi (a.t 0)
    rw [sub_zero,(v.scene.move_origin _).1]
    linarith only [(a.radial 0 i).1,(a.length 0 i).2,P.A.hi_pos (a.t 0)]
  pick k i := a.query k.succ i-P.Q f o
  radius k i := a.len k.succ i
  dist k i := a.length k.succ i
  edge j := member j
  second j := (G.usedR j).choose_spec
  base := v.base

theorem root : a.visit.root = a.query 0 v.base-P.Q f o := rfl

theorem altitude : |a.visit.z0-P.r0 f| ≤ ρ/2 := by
  rw [Visit.z0,a.root,(v.scene.move_origin _).2]
  exact (a.close 0 v.base).2

theorem inside (h : a.visit.Window X) :
    Window g.N (P.Y f) (P.D f) (2*ρ) (X+P.Q f o) := by
  have t := v.scene.move_origin (X+P.Q f o)
  rw [add_sub_cancel_right] at t
  change ‖Height.h g.N X-0‖ ≤ ρ*P.D f ∧ |Height.z g.N X-a.visit.z0| ≤ ρ at h
  rw [sub_zero] at h
  rw [Window,← t.1,← t.2]
  have z := abs_sub_le (Height.z g.N X) a.visit.z0 (P.r0 f)
  exact ⟨by linarith only [h.1,mul_pos v.acc.pr v.pd],
    by linarith only [z,h.2,a.altitude,v.acc.pr]⟩

theorem allowed (k) (i : G.edge) : a.visit.Allowed i (a.query k i-P.Q f o) := by
  refine ⟨?_,translate_win (G:=a.good.move G) (j:=i)
    (a.good.win (G:=G) (e:=i) (a.ready k i)) _⟩
  have t := a.close k i
  change ‖Height.h g.N (_-_)-0‖ ≤ ρ*P.D f ∧ |Height.z g.N (_-_)-a.visit.z0| ≤ ρ
  rw [sub_zero,(v.scene.move_origin _).1]
  refine ⟨by linarith only [t.1,mul_pos v.acc.pr v.pd],?_⟩
  have h := abs_sub_le (Height.z g.N (a.query k i-P.Q f o)) (P.r0 f) a.visit.z0
  rw [(v.scene.move_origin _).2,abs_sub_comm (P.r0 f)] at h
  linarith only [h,t.2,a.altitude]

theorem height (k) (i : G.edge) :
    |Height.z g.N (a.visit.pick k i)-a.visit.z0| * P.D f ≤ 5000*a.visit.radius k i := by
  change |Height.z g.N (a.query k.succ i-P.Q f o)-
    Height.z g.N (a.query 0 v.base-P.Q f o)| * P.D f ≤ 5000*a.len k.succ i
  rw [← sub_sub_sub_cancel_right _ _ (P.r0 f),(v.scene.move_origin _).2,(v.scene.move_origin _).2]
  have t := a.t.strictMono (Fin.succ_pos k)
  have f := mul_le_mul_of_nonneg_right a.large (P.A.hi_pos (a.t 0)).le
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) v.pd.le).trans ?_
  linarith only [(a.radial k.succ i).2,(a.radial 0 v.base).2,f,P.A.gaps t,
    (a.length 0 v.base).2,(a.length k.succ i).1,P.A.hi_pos (a.t 0)]

theorem rays : a.visit.Rays g ω := by
  refine ⟨rfl,?_⟩
  intro k i
  change ‖Height.h g.N (a.query k.succ i-P.Q f o)-0-a.len k.succ i • g.T‖ ≤
    ω/16 * a.len k.succ i
  rw [sub_zero,(v.scene.move_origin _).1]
  exact (a.straight k.succ i).1.trans
    (mul_le_mul_of_nonneg_right
      (by linarith only [v.small,v.acc.slope,v.acc.pr]) (norm_nonneg _))

end Display

end
end Voronoi.ContactOrder
