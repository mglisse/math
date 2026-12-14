import Voronoi.Log.Visit

/-!
# Paths of centers and their ordered crossings
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Gate

open Set Exponent.Nearest LiftedSlice
open scoped unitInterval RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {i j k l : α}
variable {G : Gate E} {P Q X Y : E} {u v t L H : ℝ} {S : Set E}

theorem Cuts.level_bounds (m : G.Cuts P Q)
    (low : ‖P‖^2 ∈ Set.Icc L H) (high : ‖Q‖^2 ∈ Set.Icc L H) :
    G.height P Q ∈ Set.Icc L H := by
  obtain ⟨p,q⟩ := m.open_seg
  unfold height
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left low.1 (sub_nonneg.mpr q.le),
      mul_le_mul_of_nonneg_left high.1 p.le],
    by nlinarith only [mul_le_mul_of_nonneg_left low.2 (sub_nonneg.mpr q.le),
      mul_le_mul_of_nonneg_left high.2 p.le]⟩

structure Motion (G : Gate E) (A : α → Site E) (V : Finset α) (s : α → Bool)
    (i j : α) (X : E) (L H : ℝ) where
  B : ℝ → E
  cont : Continuous B
  win : ∀ t, G.Visit A V s i j (B t)
  mono : MonotoneOn (fun t => G.level (A i) (A j) (B t)) I
  root : ∃ t ∈ I, B t = X
  mem : G.level (A i) (A j) X ∈ Set.Icc L H
  first : ‖(A i).foot (B 0)‖^2 < L ∧ ‖(A j).foot (B 0)‖^2 < L
  last : H < ‖(A i).foot (B 1)‖^2 ∧ H < ‖(A j).foot (B 1)‖^2

namespace Motion

variable {W : Finset α} (p : G.Motion A V s i j X L H) (sk : Skew A)

def shrink (p : G.Motion A V s i j X L H) (sub : W ⊆ V) (m : i ∈ W) (n : j ∈ W) :
    G.Motion A W s i j X L H :=
  ⟨p.B,p.cont,fun t => (p.win t).shrink sub m n,p.mono,p.root,p.mem,p.first,p.last⟩

theorem actual (p : G.Motion A V s i j X L H) : G.Visit A V s i j X := by
  obtain ⟨t,_,e⟩ := p.root
  exact e ▸ p.win t

theorem low (p : G.Motion A V s i j X L H) : G.low < H :=
  p.actual.high.trans_le p.mem.2

theorem first_level (p : G.Motion A V s i j X L H) : G.level (A i) (A j) (p.B 0) ≤ L := by
  obtain ⟨b,c⟩ := p.first
  exact ((p.win 0).cuts.level_bounds
    (L:=0) ⟨sq_nonneg _,b.le⟩ ⟨sq_nonneg _,c.le⟩).2

theorem last_level (p : G.Motion A V s i j X L H) : H ≤ G.level (A i) (A j) (p.B 1) := by
  obtain ⟨b,c⟩ := p.last
  exact ((p.win 1).cuts.level_bounds (H:=max (‖(A i).foot (p.B 1)‖^2) (‖(A j).foot (p.B 1)‖^2))
    ⟨b.le,le_max_left _ _⟩ ⟨c.le,le_max_right _ _⟩).1

noncomputable def ribbon (p : G.Motion A V s i j X L H) (sk : Skew A) : Ribbon L H :=
  let c := G.through (A i) (A j) p.B p.cont (fun t => (p.win t).cuts)
    (fun t => (p.win t).center sk)
  ⟨_,_,c.1,c.2,p.mono,p.first_level,p.last_level⟩

theorem meets (p : G.Motion A V s i j X L H) (sk : Skew A) :
    (p.ribbon sk).Hits (G.level (A i) (A j) X) (G.angle (A i) (A j) X) := by
  obtain ⟨t,h,e⟩ := p.root
  exact ⟨t,h,congrArg (G.level (A i) (A j)) e,congrArg (G.angle (A i) (A j)) e⟩

theorem separate (p : G.Motion A V s i j X L H) (d : G.Motion A V s k l Y L H)
    (sk : Skew A) (diff : ¬ (i = k ∧ j = l)) : (p.ribbon sk).Separate (d.ribbon sk) := by
  rintro h a b _ ⟨u,_,lu,au⟩ ⟨v,_,lv,av⟩ e
  exact diff ((p.win u).unique sk (d.win v) (lu.trans lv.symm) (au.trans (e.trans av.symm)))

noncomputable def region (p : G.Motion A V s i j X L H) (sk : Skew A) :=
  {z : ℂ | ∃ t u : ℝ, u ∈ I ∧ ((p.win t).chord sk).height u = H ∧
    t ∈ I ∧ G.proj (((p.win t).chord sk).point u) = z}

theorem halves (p : G.Motion A V s i j X L H) (d : G.Motion A V s k l Y L H)
    (sk : Skew A) {z : ℂ} (m : z ∈ p.region sk) (n : z ∈ d.region sk) :
    (0 ≤ z.im → i = k) ∧ (z.im ≤ 0 → j = l) := by
  obtain ⟨t,u,hu,c,_,rfl⟩ := m
  obtain ⟨s,v,hv,f,_,eq⟩ := n
  exact (p.win t).both sk (d.win s) p.low hu hv c f eq.symm

theorem crosses (p : G.Motion A V s i j X L H) (sk : Skew A)
    {z : ℂ} (m : z ∈ p.region sk) (eq : z.im = 0) : (p.ribbon sk).Hits H z.re := by
  obtain ⟨t,u,_,c,mt,rfl⟩ := m
  have g := ((p.win t).clear sk p.low c).sign.2.2.mp eq
  have e := (p.win t).cuts.only g
  subst u
  exact ⟨_,mt,c,rfl⟩

theorem bridge (p : G.Motion A V s i j X L H) (sk : Skew A) :
    JoinedIn (p.region sk) (G.proj (vertex A s H i)) (G.proj (vertex A s H j)) := by
  let C (t : ℝ) := (p.win t).chord sk
  have lh := p.mem.1.trans p.mem.2
  obtain ⟨d⟩ := path_exists C H ((foot_continuous (A i)).comp p.cont)
    ((foot_continuous (A j)).comp p.cont)
    ⟨p.first.1.trans_le lh,p.first.2.trans_le lh⟩ p.last
  have inc : (G.proj ∘ d.pos) '' I ⊆ p.region sk := by
    rintro z ⟨t,ht,rfl⟩
    obtain ⟨a,b⟩ := d.cert.range t ht
    exact ⟨_,_,b,d.level ht,a,rfl⟩
  have cont := G.continuous.comp d.continuous_pos
    (fun t ht => (p.win (d.τ t)).clear sk p.low (d.level ht))
  rcases d.endpoints (vertex A s H i) (vertex A s H j)
    (fun t _ eq => LiftedSlice.unique _ ⟨_,(p.win t).first,rfl⟩ eq)
    (fun t _ eq => LiftedSlice.unique _ ⟨_,(p.win t).second,rfl⟩ eq) with ⟨l,r⟩ | ⟨l,r⟩
  · exact JoinedIn.ofLine cont (congrArg G.proj l) (congrArg G.proj r) inc
  · exact (JoinedIn.ofLine cont (congrArg G.proj l) (congrArg G.proj r) inc).symm

theorem signs (p : G.Motion A V s i j X L H) :
    0 ≤ (G.proj (vertex A s H i)).im ∧ (G.proj (vertex A s H j)).im ≤ 0 := by
  have lh := p.mem.1.trans p.mem.2
  have get (a : α) (lo : ‖(A a).foot (p.B 0)‖^2 < L)
      (hi : H < ‖(A a).foot (p.B 1)‖^2)
      (side : ∀ t, LiftedSlice.side (s a) ((A a).station (p.B t))) :
      ∃ t, (A a).foot (p.B t) = vertex A s H a := by
    obtain ⟨t,_,eq⟩ := intermediate_value_Icc zero_le_one
      (((foot_continuous (A a)).comp p.cont).norm.pow 2).continuousOn
      (show H ∈ Set.Icc (‖(A a).foot (p.B 0)‖^2) (‖(A a).foot (p.B 1)‖^2) from
        ⟨lo.le.trans lh,hi.le⟩)
    exact ⟨t,LiftedSlice.unique _ ⟨_,side t,rfl⟩ eq⟩
  obtain ⟨t,l⟩ := get i p.first.1 p.last.1 (fun t => (p.win t).first)
  obtain ⟨u,r⟩ := get j p.first.2 p.last.2 (fun t => (p.win t).second)
  rw [← l,← r]
  exact ⟨(clear_of (p.win t).cuts.pos.ne').sign.1.mpr (p.win t).cuts.pos.le,
    (clear_of (p.win u).cuts.neg.ne).sign.2.1.mpr (p.win u).cuts.neg.le⟩

end Motion

end Gate

end Voronoi.Log
