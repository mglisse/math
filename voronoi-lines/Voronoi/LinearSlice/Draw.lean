import Voronoi.LinearSlice.Arc

/-!
# Reading all vertical comparisons on the interpolated path
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

def sign (f : View) (A : α → Site R3) (i j : α) (X : R3) (c : α) :=
  (word f A i j X c).2.2

structure Draw (f : View) (A : α → Site R3) (V : Finset α) (s : α → Bool)
    (i j : α) (X : R3) (H : ℝ) : Prop where
  mem : Win A V s i j X
  pi : f.up (A i)
  pj : f.up (A j)
  ord : InOrder f A V i j X H
  path : JoinedIn (cut f A V s i j X H) (f.loc (A i) H) (f.loc (A j) H)

theorem Draw.arc (w : Draw f A V s i j X H)
    (d : (f.loc (A i) H).re < (f.loc (A j) H).re) :
    Arc (cut f A V s i j X H) (f.loc (A i) H) (f.loc (A j) H) := by
  refine ⟨w.path,?_,?_⟩
  · rintro _ ⟨Y,m,t,_,e,rfl⟩ h
    have z := hits e h
    unfold chord at z
    rw [View.mix_x,lin,f.clear w.pi,mul_zero,zero_add] at z
    have b := ((w.ord.kept m) i w.mem.left).2 d
    exact at_height e w.pi ((mul_eq_zero.mp z).resolve_right b.ne')
  · rintro _ ⟨Y,m,t,_,e,rfl⟩ h
    have z := hits e h
    unfold chord at z
    rw [View.mix_x,lin,f.clear w.pj,mul_zero,add_zero] at z
    have a := ((w.ord.kept m) j w.mem.right).1 d
    exact at_other e w.pj (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right a.ne)).symm

theorem Draw.mark (w : Draw f A V s i j X H) (m : c ∈ V)
    (l : (f.loc (A i) H).re < (f.loc (A c) H).re)
    (r : (f.loc (A c) H).re < (f.loc (A j) H).re) :
    Mark (cut f A V s i j X H) (f.loc (A c) H) (sign f A i j X c) := by
  rintro _ ⟨Y,g,t,_,e,rfl⟩ h
  have b := (w.ord.kept g) c m
  have pos := sub_pos.mpr ((b.1 l).trans (b.2 r))
  have a : side (sign f A i j X c) (f.det (A c) ((A i).foot Y) ((A j).foot Y)) :=
    (g.2 c m).2.2
  rw [View.det_at (hits e h),side] at a
  change (if sign f A i j X c then _ else _)
  split
  · next eq =>
      rw [if_pos eq] at a
      have u : 0 ≤ f.dy (A c) (chord A i j Y t) := nonneg_of_mul_nonneg_right a pos
      rwa [View.dy,e,sub_nonneg] at u
  · next eq =>
      rw [if_neg eq] at a
      have u : f.dy (A c) (chord A i j Y t) ≤ 0 := nonpos_of_mul_nonpos_right a pos
      rwa [View.dy,e,sub_nonpos] at u

theorem across (sk : Skew A)
    (g : Draw f A V s i j X H) (t : Draw f A V s c d Y H)
    (a : (f.loc (A i) H).re < (f.loc (A c) H).re)
    (b : (f.loc (A c) H).re < (f.loc (A j) H).re)
    (e : (f.loc (A j) H).re < (f.loc (A d) H).re) :
    sign f A i j X c ≠ sign f A c d Y j := by
  have u {x y : α} (d : (f.loc (A x) H).re < (f.loc (A y) H).re) : x ≠ y :=
    fun e => d.ne (congrArg (fun x => (f.loc (A x) H).re) e)
  exact interleaved (g.arc (a.trans b)) (t.arc (b.trans e))
    (disjoint sk (u a) (u (a.trans (b.trans e))) (u b).symm (u e)) a b e
    (g.mark t.mem.left a b) (t.mark g.mem.right b e)

theorem inside (sk : Skew A)
    (g : Draw f A V s i j X H) (t : Draw f A V s c d Y H)
    (a : (f.loc (A i) H).re < (f.loc (A c) H).re)
    (b : (f.loc (A c) H).re < (f.loc (A d) H).re)
    (e : (f.loc (A d) H).re < (f.loc (A j) H).re) :
    sign f A i j X c = sign f A i j X d := by
  have u {x y : α} (d : (f.loc (A x) H).re < (f.loc (A y) H).re) : x ≠ y :=
    fun e => d.ne (congrArg (fun x => (f.loc (A x) H).re) e)
  exact nested (g.arc (a.trans (b.trans e))) (t.arc b)
    (disjoint sk (u a) (u (a.trans b)) (u (b.trans e)).symm (u e).symm) a b e
    (g.mark t.mem.left a (b.trans e)) (g.mark t.mem.right (a.trans b) e)

end
end Voronoi.LinearSlice
