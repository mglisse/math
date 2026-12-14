import Voronoi.Exposure.PolarSteps
import Voronoi.AngularScale.Coded

/-!
# Ordering angular pairs on the perturbed lines
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Polar Count Angular AngularScale AngularCount

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {f : Frame R3} {p : Parameters R3 1} {A C : Fin b → ℝ}
variable {r' s' : Fin (S.k+2)} {F : S.label → S.label → Prop}
variable {D : S.label → Site R3} {safe : Safety S}

variable {q : ℕ} {a c : Fin b → ℝ} {N : R3}

def Observed (Y : Layout S) (p : Parameters R3 1) (g : Fin m → Frame R3)
    (A C : Fin b → ℝ) (u : Fin m × Bool) (t : Fin b) (x y : S.label) :=
  Tracked Y (axes (g u.1) u.2) p (A t) (C t) x y ∧
  statistic (axes (g u.1) u.2) (orient (g u.1) u.2 ∘ Y.1) (4*(A t/2)) x ≤
    statistic (axes (g u.1) u.2) (orient (g u.1) u.2 ∘ Y.1) (4*(A t/2)) y

def AllFrames (Y : Layout S) (p : Parameters R3 1) (g : Fin m → Frame R3)
    (A C : Fin b → ℝ) : Prop :=
  ∀ k t i j W, Witness S (g k).N (p.δ/2) W i j →
    β S (g k).N W ∈ Ioo (A t) (C t) → ‖ray (g k).N (S.X W)-(g k).T‖ < p.δ →
      Tracked Y (g k) p (A t) (C t) i j

theorem prepare (S : Sample R3 (some d)) (p : Parameters R3 1) (g : Fin m → Frame R3)
    (A C : Fin b → ℝ) :
    ∃ Y : Layout S, AllFrames Y p g A C ∧ Good Y (fun _ _ _ _ _ => True) := by
  apply realize
  exact eventually_all.mpr fun k => eventually_all.mpr fun t =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => tracked (g k) p (A t) (C t) i j

theorem code (unit : ‖N‖ = 1) (g : Fin m → Frame R3) (h : R3 → Fin m)
    (near : ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
      (g (h T)).N = N ∧ ‖T-(g (h T)).T‖ < p.δ)
    (all : AllFrames Y p g A C) (room : ∀ t, Icc (a t) (c t) ⊆ Ioo (A t) (C t))
    (e : Across S N (p.δ/2) a c i j) (t) :
    ∃ u, Observed Y p g A C u t i j := by
  obtain ⟨W,w,v⟩ := e t
  let k := h (ray N (S.X W))
  obtain ⟨n,d⟩ := near _ w.unit (perpendicular unit _)
  have f := all k t i j W
  rw [show (g k).N = N from n] at f
  obtain ⟨r,o⟩ := order_code (g k) Y.1 i j (4*(A t/2))
  refine ⟨(k,r),?_,o⟩
  simpa only [Tracked,Polar.Window,axes_N,axes_T] using f w (room t v) d

theorem coded [Nonempty S.label] (p : Parameters R3 1) (sc : Scale p.ε p.K)
    (I : Intervals p A C) (roles : RoleGraph S F r' s') (good : Good Y safe)
    (off : ∀ ⦃x y⦄, F x y → ‖(Y.1 x).p‖ ≤ ‖(Y.1 y).p‖)
    (g : Fin m → Frame R3)
    (codes : ∀ x y, F x y → ∀ t, ∃ u, Observed Y p g A C u t x y)
    (many : Fintype.card (Fin m × Bool) * layers (p.d.count + loss d 7) < b) :
    Sparse univ F q (enough m b * cost (layers (p.d.count + loss d 7))) := by
  refine Sparse.steps (Observed Y p g A C) many codes ?_
  intro u t
  let H := fun x y => F x y ∧ ∀ k, Observed Y p g A C u (t k) x y
  have rg : RoleGraph S H r' s' := roles.sub fun _ _ e => e.1
  let L := orient (g u.1) u.2 ∘ Y.1
  have exact' (i) : (Y.1 i).Same (L i) := same (g u.1) u.2 (Y.1 i)
  have run := observations p I good rg exact' (fun i => forward (g u.1) u.2 (Y.1 i))
    (t 0) (Count.tail t) (first_tail t) (fun _ _ e => (e.2 0).1)
    (fun k _ _ e => (e.2 k.succ).1) (fun k _ _ e => (e.2 k.succ).2)
  refine on_layers run sc le_rfl (left:=fun i => S.color i = r')
    (fun _ _ e => ⟨(rg.color e).1,fun v => rg.diff (v.symm.trans (rg.color e).2)⟩) ?_
  intro i j e
  rw [(exact' i).1,(exact' j).1]
  exact off e.1

end
end Voronoi.Exposure
