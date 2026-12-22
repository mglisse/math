import Voronoi.Switches.Window

/-!
# One generic family witnessing every consecutive change on every vertical pair
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

/-- Strict minima at r+1 samples of the envelope. -/
structure Word (P : α → Polynomial ℝ) (r : ℕ) where
  z : Fin (r+1) → ℝ
  winner : Fin (r+1) → α
  degree : ∀ i, (P i).natDegree ≤ 3
  inc : StrictMono z
  change : ∀ i : Fin r, winner i.castSucc ≠ winner i.succ
  least : ∀ i, LeastAt P (winner i) (z i)

def quad (j : Fin m) (i k : α) : Finset (Label m α) :=
  insert (Sum.inr k) (group j i)

def tri (j : Fin m) (i k : α) : Finset (Label m α) :=
  {Sum.inl j.castSucc, Sum.inr i, Sum.inr k}

abbrev Index (m r : ℕ) := Fin m × Fin r

def Word.start (W : Word P r) (u : Index m r) := W.winner u.2.castSucc

def Word.inside (W : Word P r) (u : Index m r) :=
  Ioo (W.z u.2.castSucc) (W.z u.2.succ)

/-- We keep both a vertex in the line diagram and a root of a difference
of two polynomials. Their heights can differ within one sample interval. -/
structure Grid (W : Word P r) (m : ℕ) where
  L : Label m α → Site R3
  generic : Generic L
  other : Index m r → α
  vertex : Index m r → R3
  root : Index m r → ℝ
  diff : ∀ u, other u ≠ W.start u
  whereV : ∀ u, vertex u 2 ∈ W.inside u
  whereR : ∀ u, root u ∈ W.inside u
  win : ∀ u, Exact L (quad u.1 (W.start u) (other u)) (vertex u)
  eq : ∀ u, (P (W.start u)).eval (root u) = (P (other u)).eval (root u)

theorem Word.draw [Fintype α] (W : Word P r) (m : ℕ) :
    Nonempty (Grid W m) := by
  let F (u : Index m r) := fun L => Event L P u.1 (W.start u)
    (W.z u.2.castSucc) (W.z u.2.succ)
  have every (u : Index m r) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (family m P ε), Generic B → F u B := by
    obtain ⟨_,bd⟩ := get_bound P (W.z u.2.castSucc) (W.z u.2.succ)
    exact switch W.degree bd (W.least _) (W.least _)
      (W.inc Fin.castSucc_lt_succ) (W.change u.2) u.1
  obtain ⟨ε,g⟩ := (eventually_all.mpr every).exists
  obtain ⟨L,h,G⟩ := mem_closure_iff_nhds.mp (generic_dense (family m P ε)) _
    (eventually_all.mpr g)
  have e (u : Index m r) : F u L := h u G
  unfold F Event Meets at e
  choose k d p loc haveW using e
  choose z pos t using fun u => (d u).2
  exact ⟨⟨L,G,k,p,z,fun u => (d u).1,loc,pos,haveW,t⟩⟩

theorem Word.unique (W : Word P r) {u v : Index m r}
    (m₁ : z ∈ W.inside u) (m₂ : z ∈ W.inside v) : u.2 = v.2 := by
  have a : ∀ u v : Index m r, z ∈ W.inside u → z ∈ W.inside v → u.2 ≤ v.2 := by
    intro w x p q
    have d := W.inc.lt_iff_lt.mp (p.1.trans q.2)
    exact Nat.le_of_lt_succ d
  exact le_antisymm (a u v m₁ m₂) (a v u m₂ m₁)

end
end Voronoi.Switches
