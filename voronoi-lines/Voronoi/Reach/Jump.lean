import Voronoi.Reach.Basic

/-!
# Signs force a jump beyond the entire reach
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

def Scene.dist (o : Scene α h) (x y : α) := o.r y - o.r x

theorem Scene.reverse_dist (o : Scene α h) (x y : α) : o.rev.dist x y = o.dist y x := by
  have := o.cap x
  have := o.cap y
  simp only [dist,rev]
  omega

/-- Each reference is longer than the edge it accompanies. It must
belong to the tested graph, but need not itself have references. -/
structure Refs (X : Fin b → Scene α h) (G : α → α → Prop)
    (L R : α → α) (x y : α) : Prop where
  mem : G x y
  first : G (L y) y
  second : G x (R x)
  lo : ∀ i, (X i).r (L y) < (X i).r x
  inc : ∀ i, (X i).r x < (X i).r y
  hi : ∀ i, (X i).r y < (X i).r (R x)

theorem Refs.rev (m : Refs X G L R x y) :
    Refs (fun i => (X i).rev) (fun u v => G v u) R L y x :=
  ⟨m.mem,m.second,m.first,fun i => (X i).rev_lt.mpr (m.hi i),
    fun i => (X i).rev_lt.mpr (m.inc i),fun i => (X i).rev_lt.mpr (m.lo i)⟩

theorem Refs.sub (m : Refs X G L R x y) (t : Fin n ↪o Fin b) :
    Refs (X ∘ t) G L R x y :=
  ⟨m.mem,m.first,m.second,fun i => m.lo (t i),fun i => m.inc (t i),fun i => m.hi (t i)⟩

def Scene.sign (o : Scene α h) (L : α → α) (u v : α) := o.side (L v) v u

/-- If the shorter edge at v reaches beyond y, two nested pairs
and the two interleavings through that reach force opposite signs. -/
theorem beyond {t a : α}
    (tu : o.r t < o.r u) (au : o.r a < o.r u) (uw : o.r u < o.r w)
    (wv : o.r w < o.r v) (vy : o.r v < o.r y) (yz : o.r y < o.r z)
    (h₁ : o.check a y u v) (h₂ : o.check a y w v) (h₃ : o.check a y w z)
    (h₄ : o.check u y w z) (h₅ : o.check u y w v) (h₆ : o.check t v u y) :
    o.side t v u ≠ o.side a y u := by
  have uv := uw.trans wv
  have aw := au.trans uw
  have wy := wv.trans vy
  have e : o.side a y w = o.side u y w := by
    have d := h₃.2 aw wy yz
    have g := h₄.2 uw wy yz
    exact (show ∀ x y z : Bool, x ≠ z → y ≠ z → x = y by decide) _ _ _ d g
  rw [h₁.1 au uv vy,← h₂.1 aw wv vy,e,h₅.1 uw wv vy]
  exact h₆.2 tu uv vy

theorem jump (p : Checks X G k)
    (f : Refs X G L R w v) (e : Refs X G L R u v) (g : Refs X G L R u y) :
    Usually (6*k) (fun i => (X i).r u < (X i).r w → (X i).r v < (X i).r y →
      (X i).sign L u v = (X i).sign L u y →
      (X i).dist w (R w) < (X i).dist u y) := by
  have s := ((p g.first e.mem).and (p g.first f.mem)).and
    (((p g.first f.second).and (p g.mem f.second)).and
      ((p g.mem f.mem).and (p e.first g.mem)))
  rw [show 6*k = (k+k)+((k+k)+(k+k)) by omega]
  refine s.imp ?_
  rintro i ⟨⟨a,b⟩,⟨c,d⟩,m,n⟩ uw vy eq
  by_contra! h
  have yz : (X i).r y < (X i).r (R w) := by
    have := g.inc i
    unfold Scene.dist at h
    omega
  exact beyond (e.lo i) (g.lo i) uw (f.inc i) vy yz a b c d m n eq

end
end Voronoi.Reach
