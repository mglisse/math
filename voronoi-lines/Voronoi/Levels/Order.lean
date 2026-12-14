import Voronoi.Arbitrary.Tags

/-!
# A height with three coordinate tie breakers
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Frame

noncomputable def H (o x : R3) := inner ℝ (x-o) (x-o)

@[fun_prop] theorem height_cont (o : R3) : Continuous (H o) := by unfold H; fun_prop

theorem height_eq (o x : R3) : H o x = dist x o ^ 2 := by
  rw [H,real_inner_self_eq_norm_sq,dist_eq_norm]

def Before (f : R3 → ℝ) (P : R3 → R3 → Prop) (x y : R3) :=
  f x ≤ f y ∧ (f x = f y → P x y)

noncomputable def coord (v x : R3) := inner ℝ x v

@[fun_prop] theorem coord_cont (v : R3) : Continuous (coord v) := by unfold coord; fun_prop

def Prefer (o : R3) :=
  Before (H o) (Before (coord euclidean.N) (Before (coord euclidean.T)
    (Before (coord euclidean.e) (fun _ _ => True))))

def OnCompact (P : R3 → R3 → Prop) :=
  ∀ W : Set R3, IsCompact W → W.Nonempty → ∃ x ∈ W, ∀ y ∈ W, P x y

theorem precede {f : R3 → ℝ} {P : R3 → R3 → Prop} (c : Continuous f) (g : OnCompact P) :
    OnCompact (Before f P) := by
  intro W w ne
  obtain ⟨y,m,q⟩ := w.exists_isMinOn ne c.continuousOn
  obtain ⟨x,⟨a,b⟩,h⟩ := g (W ∩ {z | f z = f y})
    (w.inter_right (isClosed_eq c continuous_const)) ⟨y,m,rfl⟩
  change f x = f y at b
  exact ⟨x,a,fun z t => ⟨b.le.trans (q t),fun e => h _ ⟨t,e.symm.trans b⟩⟩⟩

theorem prefer_compact (o : R3) : OnCompact (Prefer o) := by
  refine precede (height_cont o) (precede (coord_cont _) (precede (coord_cont _)
    (precede (coord_cont _) ?_)))
  intro W _ ne
  obtain ⟨x,m⟩ := ne
  exact ⟨x,m,fun _ _ => trivial⟩

def Minimum (o : R3) (W : Set R3) (x : R3) := x ∈ W ∧ ∀ y ∈ W, Prefer o x y

def Low (o : R3) (W : Set R3) (x : R3) :=
  x ∈ W ∧ ∀ᶠ y in 𝓝 x, y ∈ W → Prefer o x y

theorem minimum_exists {W : Set R3} (o : R3) (w : IsClosed W) (ne : W.Nonempty) :
    ∃ x, Minimum o W x := by
  obtain ⟨p,m⟩ := ne
  let R := dist p o
  have b : p ∈ Metric.closedBall o R := Metric.mem_closedBall.mpr le_rfl
  obtain ⟨x,⟨a,l⟩,g⟩ := prefer_compact o _ ((isCompact_closedBall o R).inter_left w) ⟨p,m,b⟩
  refine ⟨x,a,?_⟩
  intro y hy
  by_cases t : y ∈ Metric.closedBall o R
  · exact g _ ⟨hy,t⟩
  · have f : H o x < H o y := by
      rw [height_eq,height_eq]
      exact pow_lt_pow_left₀ ((Metric.mem_closedBall.mp l).trans_lt
        (lt_of_not_ge (mt Metric.mem_closedBall.mpr t))) dist_nonneg (by decide)
    exact ⟨f.le,fun e => (f.ne e).elim⟩

theorem Minimum.low {W W' : Set R3} (g : Minimum o W x) (m : x ∈ W')
    (sub : ∀ᶠ y in 𝓝 x, y ∈ W' → y ∈ W) : Low o W' x :=
  ⟨m,sub.mono fun y p b => g.2 y (p b)⟩

theorem Minimum.bound {W : Set R3} (g : Minimum o W x) (m : y ∈ W) : H o x ≤ H o y :=
  (g.2 _ m).1

end Voronoi.Levels
