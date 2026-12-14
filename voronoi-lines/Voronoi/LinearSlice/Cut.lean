import Voronoi.LinearSlice.Return

/-!
# The physical slice and disjointness of independent edges
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

def chord (A : α → Site R3) (i j : α) (Y : R3) (t : ℝ) :=
  mix t ((A i).foot Y) ((A j).foot Y)

def cut (f : View) (A : α → Site R3) (V : Finset α) (s : α → Bool)
    (i j : α) (X : R3) (H : ℝ) : Set ℂ :=
  {z | ∃ Y ∈ track f A V s i j X, ∃ t ∈ Icc (0:ℝ) 1,
    f.Z (chord A i j Y t) = H ∧ f.xy (chord A i j Y t) = z}

theorem different {S : Set R3} (a b : Chord S)
    (aa : a.a ≠ b.a) (ab : a.a ≠ b.b) (ba : a.b ≠ b.a) (bb : a.b ≠ b.b)
    (l : t ∈ Icc (0:ℝ) 1) (r : z ∈ Icc (0:ℝ) 1) : a.point t ≠ b.point z := by
  intro eq
  have e : b.value (a.point t) = a.height t := by
    refine le_antisymm (b.supported a l) ?_
    have h := a.supported b r
    rw [← a.exposed t,eq,b.exposed z]
    exact h
  rcases l.1.eq_or_lt with h|h
  · have g := b.exhaustive _ a.ha
    exact (g (by simpa [Chord.value,Chord.point,Chord.height,← h] using e)).elim aa ab
  rcases l.2.eq_or_lt with u|u
  · have g := b.exhaustive _ a.hb
    exact (g (by simpa [Chord.value,Chord.point,Chord.height,u] using e)).elim ba bb
  exact (a.equal_chords b ⟨h,u⟩ e).elim (fun v => aa v.1) (fun v => ab v.1)

theorem disjoint (sk : Skew A) (ic : i ≠ c) (id : i ≠ d) (jc : j ≠ c) (jd : j ≠ d) :
    Disjoint (cut f A V s i j X H) (cut f A V s c d Y H) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨P,p,t,l,h,rfl⟩ ⟨Q,q,u,r,k,e⟩
  have a : Win A V s i j P := p.1
  have b : Win A V s c d Q := q.1
  exact different (a.chord sk) (b.chord sk)
    (sk.disjoint _ _ ic _ _) (sk.disjoint _ _ id _ _) (sk.disjoint _ _ jc _ _)
    (sk.disjoint _ _ jd _ _) l r (f.same (h.trans k.symm) e.symm)

theorem start (e : t = 0) : chord A i j Y t = (A i).foot Y := by
  simp [chord,mix,e]

theorem finish (e : t = 1) : chord A i j Y t = (A j).foot Y := by
  simp [chord,mix,e]

theorem at_height (h : f.Z (chord A i j Y t) = H) (p : f.up (A i)) (e : t = 0) :
    f.xy (chord A i j Y t) = f.loc (A i) H := by
  rw [← h,start e]
  exact f.at_foot p _

theorem at_other (h : f.Z (chord A i j Y t) = H) (p : f.up (A j)) (e : t = 1) :
    f.xy (chord A i j Y t) = f.loc (A j) H := by
  rw [← h,finish e]
  exact f.at_foot p _

end
end Voronoi.LinearSlice
