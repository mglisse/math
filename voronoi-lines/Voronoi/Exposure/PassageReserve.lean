import Voronoi.Exposure.PassageOrigin

/-!
# An early record provides a strict reference for all later bands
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

open Log

theorem displaced_origin (w : Across S M s i j W l u) :
    ∃ (f : Frame R3) (O : R3), f.e = Frame.direction M.normal ∧ inner ℝ O M.normal = M.offset ∧
    ∀ T a c, S.Hit T a c → 2*inner ℝ (S.X T) O-2*(S.L a).score (S.X T) < u ∧
      pole f O (S.Q T a) (S.Q T c) u ≠ 0 := by
  obtain ⟨f,axis⟩ := Wall.align Frame.euclidean w.2
  obtain ⟨t,mt,eq⟩ := Wall.on_segment w.2
  let O := Gate.point (S.Q W i) (S.Q W j) t
  have n : 0 < ‖M.normal‖ := by
    refine norm_pos_iff.mpr fun k => ?_
    have h := w.2.2.trans w.2.1
    rw [k,inner_zero_right,inner_zero_right] at h
    exact lt_irrefl _ h
  have g : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ T a c, S.Hit T a c →
      2*inner ℝ (S.X T) (shift f O r)-2*(S.L a).score (S.X T) < u ∧
      pole f (shift f O r) (S.Q T a) (S.Q T c) u ≠ 0 := by
    simp only [eventually_all,eventually_and]
    intro T a c hit
    have e : 2*inner ℝ (S.X T) O-2*(S.L a).score (S.X T) < u :=
      between mt _ (upper hit i W w.1.first.2.2.2) (upper hit j W w.1.second.2.2.2)
    have ct : Continuous (fun r => 2*inner ℝ (S.X T) (shift f O r)-2*(S.L a).score (S.X T)) := by
      unfold shift
      fun_prop
    exact ⟨((ct.continuousAt (x:=0)).eventually_lt_const
      (by simpa only [shift,zero_smul,add_zero] using e)).filter_mono nhdsWithin_le_nhds,
      displaced _ _ _ _ _⟩
  obtain ⟨r,h⟩ := g.exists
  exact ⟨f,_,axis,along axis eq n r,h⟩

theorem reserve (early : Across S M s i j W l u) :
    ∃ R : Bool → Gate R3, ∀ ⦃a c T p z⦄, Across S M s a c T p z → u < p →
      ∃ r, Ready S (R r) s a c T p z := by
  obtain ⟨f,O,axis,atO,h⟩ := displaced_origin early
  refine ⟨Wall.gates f O u,?_⟩
  intro a c T p z w lt
  have good := Wall.passes (z:=u) axis atO w.2
  obtain ⟨base,ne⟩ := h _ _ _ w.1.hit
  rcases ne.lt_or_gt with l|r
  · exact ⟨true,w.1.hit,w.1.first,w.1.second,good,base,lt,l⟩
  · refine ⟨false,w.1.hit,w.1.first,w.1.second,⟨good.pos,good.neg⟩,base,lt,?_⟩
    change inner ℝ ((⟨f,O,u⟩ : Gate R3).crossing (S.Q T a) (S.Q T c)-O) (-f.N) < 0
    rw [inner_neg_right,neg_lt_zero]
    exact r

def poles (d m : ℕ) := Fintype.card Bool * Cut.Overlap.layers (cost d m) + 1

def sideCost (d m h : ℕ) :=
  (Fintype.card Bool)^(poles d m) * Sweep.count (Cut.Overlap.layers (cost d m)+1) h

theorem slow (d m : ℕ) : Short.Slow (sideCost d m) := by
  let b := Cut.Overlap.layers (cost d m)+1
  have p : Short.Slow (Cut.Overlap.cost b) :=
    (Short.Slow.const _).mul (LinearSlice.PlaneCost.expand_slow b
      (LinearSlice.PlaneCost.expand_slow b (LinearSlice.PlaneCost.words_slow b)))
  exact (Short.Slow.const _).mul (p.add p)

theorem one (roles : RoleGraph S F r r') (codes : Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h)
    {L H : Fin (poles d m+1) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ W, Across S M s x y W (L t) (H t)) :
    Sparse univ F q (sideCost d m h) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun _ _ g => used ⟨_,_,g⟩
  obtain ⟨i,j,f⟩ := used
  obtain ⟨_,early⟩ := pass f 0
  obtain ⟨R,test⟩ := reserve early
  let C := fun (r : Bool) (t : Fin (poles d m)) x y =>
    ∃ W, Ready S (R r) s x y W (L t.succ) (H t.succ)
  refine Sparse.steps (m:=Cut.Overlap.layers (cost d m)) C (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨W,p⟩ := pass g t.succ
    obtain ⟨r,h⟩ := test p (ord (Fin.succ_pos t))
    exact ⟨r,W,h⟩
  · intro a t
    exact finish (G:=R a) (s:=s) (L:=fun i => L (t i).succ) (H:=fun i => H (t i).succ)
      ⟨roles.diff,fun _ _ g => roles.color g.1⟩ codes size (Nat.le_succ _)
      (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr (t.strictMono lt))) (fun _ _ g => g.2)

end Flow

end
end Voronoi.Exposure
