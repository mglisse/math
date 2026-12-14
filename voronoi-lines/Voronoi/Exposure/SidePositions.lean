import Voronoi.Exposure.SideLimits

/-!
# The horizontal positions and heights after a simultaneous perturbation
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.Count Exponent.Height Exponent.NearFoot
open scoped Classical Topology
noncomputable section

namespace Slice

variable {α θ η κ ζ δ ρ ξ D t ω τ ε K : ℝ} {d q n b l m H : ℕ}
variable {N X O P Q : R3} {f : Frame R3}

variable {S : Sample R3 (some d)} {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {o W : Finset S.label} {Y : Layout S} {safe : Safety S}
variable {a : Batch G u A D (ρ/100) (ζ/100)}
variable {i : G.I} {j : G.J} {k l : Fin n} {e : G.edge}

theorem earlier (a : Batch G u A D (ρ/100) (ζ/100)) (large : 1 < κ)
    (lt : k < l) (e r : G.edge) : u.radius (a.pick k e) < u.radius (a.pick l r) :=
  (a.dist k e).2.trans_lt ((lt_mul_of_one_lt_left (A.hi_pos k) large).trans_le
    ((A.gaps lt).trans (a.dist l r).1))

theorem heights (a : Batch G u A D (ρ/100) (ζ/100)) (k l : Fin n) (e : G.edge)
    (p : Prepared S N α θ o) (large : 1 < κ) :
    ∀ᶠ Y in 𝓝 (start S), k < l →
      |z N (query a Y l e)-z N (query a Y k a.base)| * D ≤ 5000*u.radius (a.pick l e) := by
  by_cases t : k < l
  · have u : |S.Z N (a.pick l e)-S.Z N (a.pick k a.base)| * D <
        5000*u.radius (a.pick l e) := by
      linarith only [a.heights p (a.later k a.base) (a.later l e),earlier a large t a.base e,
        radius_pos a l e]
    have c : Continuous (fun Y : Layout S =>
        |z N (query a Y l e)-z N (query a Y k a.base)| * D) := by fun_prop
    exact ((c.continuousAt (x:=start S)).eventually_lt_const u).mono fun _ v _ => v.le
  · exact Eventually.of_forall fun _ h => (t h).elim

theorem along (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) (e : G.edge)
    (pos : 0 < ω) (dir : ‖u.ray (a.pick k e)-f.T‖ ≤ (ω/2)/16) :
    ∀ᶠ Y in 𝓝 (start S), Local.Along u.O f.T (h N (query a Y k e))
      (u.radius (a.pick k e)) (ω/16) := by
  let i := a.pick k e
  have p := radius_pos a k e
  have v : ‖S.W N i-u.O-u.radius i • f.T‖ < ω/16*u.radius i := by
    rw [show S.W N i-u.O = u.radius i • u.ray i from Frame.dir_eq p,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos p,mul_comm (ω/16)]
    exact mul_lt_mul_of_pos_left (dir.trans_lt (by linarith only [pos])) p
  have c : Continuous (fun Y : Layout S =>
      ‖h N (query a Y k e)-u.O-u.radius i • f.T‖) := by fun_prop
  exact ((c.continuousAt (x:=start S)).eventually_lt_const v).mono fun _ b => b.le

theorem box (a : Batch G u A D (ρ/100) (ζ/100)) (k l : Fin n) (e : G.edge)
    (p : Prepared S N α θ o) :
    ∀ᶠ Y in 𝓝 (start S), InBox N u.O (query a Y k a.base) D ρ (query a Y l e) := by
  have u1 := a.window p (a.later k a.base)
  have u2 := a.window p (a.later l e)
  have q : u.radius (a.pick l e) < ρ*D := (a.later l e).2.trans_lt (by
    linarith only [mul_pos a.pos a.pd,mul_le_mul_of_nonneg_right a.le a.pd.le])
  have t : |z N (S.X (a.pick l e))-z N (S.X (a.pick k a.base))| < ρ := by
    have r := abs_sub_le (z N (S.X (a.pick l e))) a.z0 (z N (S.X (a.pick k a.base)))
    rw [abs_sub_comm a.z0] at r
    linarith only [r,u1.2,u2.2,a.pos]
  have c : Continuous (fun Y : Layout S => ‖h N (query a Y l e)-u.O‖) := by fun_prop
  have v : Continuous (fun Y : Layout S =>
      |z N (query a Y l e)-z N (query a Y k a.base)|) := by fun_prop
  filter_upwards [(c.continuousAt (x:=start S)).eventually_lt_const q,
    (v.continuousAt (x:=start S)).eventually_lt_const t] with Y a b
  exact ⟨a.le,b.le⟩

theorem root (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n)
    (p : Prepared S N α θ o) :
    ∀ᶠ Y in 𝓝 (start S), 1/3 ≤ z N (query a Y k a.base) ∧
      ‖h N (query a Y k a.base)‖ ≤ 2*ρ*D ∧
      ∀ e, ‖h N (query a Y k e)-u.O‖ ≤ 4*A.hi k := by
  have u1 : 1/3 < S.Z N (a.pick k a.base) :=
    lt_of_lt_of_le (by norm_num) (p.height _ (a.hit k a.base).mem).1
  have c : Continuous (fun Y : Layout S => z N (query a Y k a.base)) := by fun_prop
  have b : ∀ᶠ Y in 𝓝 (start S), ∀ e, ‖h N (query a Y k e)-u.O‖ ≤ 4*A.hi k := by
    apply eventually_all.mpr
    intro e
    have v : Continuous (fun Y : Layout S => ‖h N (query a Y k e)-u.O‖) := by fun_prop
    have b : u.radius (a.pick k e) < 4*A.hi k :=
      (a.dist k e).2.trans_lt (by linarith only [A.hi_pos k])
    exact ((v.continuousAt (x:=start S)).eventually_lt_const b).mono fun _ g => g.le
  filter_upwards [(c.continuousAt (x:=start S)).eventually_const_lt u1,b,
    box a k k a.base p] with Y a' r j
  refine ⟨a'.le,(norm_le_norm_sub_add _ u.O).trans ?_,r⟩
  linarith only [j.1,a.center,mul_pos a.pos a.pd]

end Slice

end
end Voronoi.Exposure
