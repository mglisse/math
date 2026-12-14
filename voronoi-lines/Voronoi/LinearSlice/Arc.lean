import Voronoi.LinearSlice.Cut

/-!
# Joining the actual intersections by a path in the horizontal plane
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

theorem joins (pi : f.up (A i)) (pj : f.up (A j))
    (p : JoinedIn (track f A V s i j X) X Y)
    (lo : f.Z ((A i).foot X) < H ∧ f.Z ((A j).foot X) < H)
    (hi : H < f.Z ((A i).foot Y) ∧ H < f.Z ((A j).foot Y)) :
    JoinedIn (cut f A V s i j X H) (f.loc (A i) H) (f.loc (A j) H) := by
  obtain ⟨γ,h⟩ := p
  let B := γ.extend
  have good (t : ℝ) : B t ∈ track f A V s i j X := by
    have mem : B t ∈ range γ := by rw [← γ.extend_range]; exact ⟨t,rfl⟩
    obtain ⟨u,e⟩ := mem
    rw [← e]
    exact h u
  have left := (foot_continuous (A i)).comp γ.continuous_extend
  have right := (foot_continuous (A j)).comp γ.continuous_extend
  obtain ⟨τ,u,w⟩ := interpolate
    (f:=fun t => f.Z ((A i).foot (B t))-H) (g:=fun t => f.Z ((A j).foot (B t))-H)
    ((f.continuous_z.comp left).sub continuous_const)
    ((f.continuous_z.comp right).sub continuous_const)
    (sub_neg.mpr (by simpa only [B,Path.extend_zero] using lo.1))
    (sub_neg.mpr (by simpa only [B,Path.extend_zero] using lo.2))
    (sub_pos.mpr (by simpa only [B,Path.extend_one] using hi.1))
    (sub_pos.mpr (by simpa only [B,Path.extend_one] using hi.2))
  let C (t) := chord A i j (B (τ t)) (u t)
  have ht (t) (l : t ∈ Icc (0:ℝ) 1) : f.Z (C t) = H := by
    unfold C chord
    rw [f.mix_z]
    unfold lin
    linarith only [w.level _ l]
  have cont : ContinuousOn C (Icc 0 1) :=
    ((continuousOn_const.sub w.weight).smul (left.comp_continuousOn w.time)).add
      (w.weight.smul (right.comp_continuousOn w.time))
  have g : JoinedIn (cut f A V s i j X H) (f.xy (C 0)) (f.xy (C 1)) := by
    refine JoinedIn.ofLine (f:=fun t => f.xy (C t))
      (f.continuous_xy.comp_continuousOn cont) rfl rfl ?_
    rintro _ ⟨t,l,rfl⟩
    exact ⟨_,good _,_,(w.range t l).2,ht t l,rfl⟩
  have start := ht _ (left_mem_Icc.mpr zero_le_one)
  have finish := ht _ (right_mem_Icc.mpr zero_le_one)
  rcases w.ends with ⟨l,r⟩|⟨l,r⟩
  · rw [← at_height start pi l,← at_other finish pj r]
    exact g
  · rw [← at_height finish pi r,← at_other start pj l]
    exact g.symm

def InOrder (f : View) (A : α → Site R3) (V : Finset α)
    (i j : α) (X : R3) (H : ℝ) :=
  ∀ c ∈ V,
    ((f.loc (A i) H).re < (f.loc (A c) H).re → f.dx (A c) ((A i).foot X) < 0) ∧
    ((f.loc (A c) H).re < (f.loc (A j) H).re → 0 < f.dx (A c) ((A j).foot X))

theorem InOrder.kept (a : InOrder f A V i j X H) (m : Y ∈ track f A V s i j X) :
    InOrder f A V i j Y H := by
  intro c hc
  have h := m.2 c hc
  exact ⟨fun d => h.1 (decide_eq_true ((a c hc).1 d)),
    fun d => h.2.1 (decide_eq_true ((a c hc).2 d))⟩

theorem hits (e : f.Z (chord A i j Y t) = H)
    (eq : (f.xy (chord A i j Y t)).re = (f.loc M H).re) :
    f.dx M (chord A i j Y t) = 0 := by
  rw [View.dx,e,eq,sub_self]

end
end Voronoi.LinearSlice
