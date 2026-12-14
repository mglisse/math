import Voronoi.Anchors.Branches

/-!
# Disjoint subtrees at a fixed depth of the decomposition
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι α β : Type} [MetricSpace E] {S T U A : Finset E} {x y z : E}
variable {K R : ℝ} {D B h n m t u k r : ℕ}
variable {f : Grid S} {M L : Finset ι} {V : ι → Finset E} {d : ι → ℝ}
variable {p g : ι → E} {i j : ι} {b : Option E}

/-- The feet, together with the representative, are on both sides of
the boundary of this cell. -/
def Across (f : Grid S) (V : ι → Finset E) (g : ι → E) (t : ℕ) (z : E) (i : ι) :=
  ∃ x ∈ V i, ¬(f.point t x = z ↔ f.point t (g i) = z)

def Ball (M : Finset ι) (V : ι → Finset E) (d : ι → ℝ) :=
  ∃ z : E, ∃ s : ℝ, 0 < s ∧ ∀ i ∈ M, s ≤ 256*d i ∧ ∃ x ∈ V i, dist x z ≤ s

/-- At most one group can have contacts inside and outside any cell. -/
structure Layer (f : Grid S) (M : Finset ι) (V : ι → Finset E) (d : ι → ℝ)
    (g : ι → E) : Prop where
  rep : ∀ i ∈ M, ∃ j ∈ M, g i ∈ V j
  ball : ∀ i ∈ M, Ball (M.filter fun j => g j = g i) V d
  unique : ∀ t z, ∀ i ∈ M, ∀ j ∈ M, Across f V g t z i → Across f V g t z j → g i = g j

theorem single_layer [Nonempty E] (s : Tiles f M V d)
    (cut : ∀ i ∈ M, Tiles.take f V d t z i) : ∃ g, Layer f M V d g := by
  rcases M.eq_empty_or_nonempty with h|⟨j,hj⟩
  · subst M
    exact ⟨fun _ => Classical.arbitrary E,by constructor <;> simp⟩
  obtain ⟨x,hx⟩ := s.full _ hj
  refine ⟨fun _ => x,fun _ _ => ⟨j,hj,hx⟩,?_,fun _ _ _ _ _ _ _ _ => rfl⟩
  intro i _
  refine ⟨z,2*f.scale t,mul_pos (by norm_num) (f.pos t),?_⟩
  intro k hk
  have m := (mem_filter.mp hk).1
  obtain ⟨a,y,hy,e⟩ := cut _ m
  refine ⟨by linarith only [a],y,hy,?_⟩
  rw [← e,dist_comm]
  exact f.near t y (s.sub _ m hy)

theorem across_branch {c : ι → Option E} {v : ℕ}
    (loc : ∀ i ∈ M, ∀ y ∈ V i, f.branch t z y = c i)
    (r : ∀ i ∈ M, f.branch t z (g i) = c i)
    (hi : i ∈ M) (hj : j ∈ M) (a : Across f V g v y i) (b : Across f V g v y j) :
    c i = c j := by
  have rule (k : ι) (hk : k ∈ M) (e : Across f V g v y k) :
      ∃ x, f.point v x = y ∧ f.branch t z x = c k ∧ (t ≤ v → c k = none) := by
    obtain ⟨w,hw,no⟩ := e
    have ne : f.point v w ≠ f.point v (g k) := fun h => no (by rw [h])
    have zero (l : t ≤ v) : c k = none :=
      (loc _ hk _ hw).symm.trans (Grid.outside ((loc _ hk _ hw).trans (r _ hk).symm)
        (fun e => ne (f.coarser l e)))
    by_cases q : f.point v w = y
    · exact ⟨w,q,loc _ hk _ hw,zero⟩
    exact ⟨g k,by tauto,r _ hk,zero⟩
  obtain ⟨x,p,r,u⟩ := rule _ hi a
  obtain ⟨w,q,s,l⟩ := rule _ hj b
  rcases lt_or_ge v t with h|h
  · exact r.symm.trans ((Grid.same h (p.trans q.symm)).trans s)
  · exact (u h).trans (l h).symm

theorem combine {c : ι → Option E}
    (loc : ∀ i ∈ M, ∀ y ∈ V i, f.branch t z y = c i)
    (each : ∀ b, ∃ g, Layer f (M.filter fun i => c i = b) V d g) :
    ∃ g, Layer f M V d g := by
  choose r h using each
  let g (i : ι) := r (c i) i
  have rep (i) (hi : i ∈ M) : ∃ j ∈ M, c j = c i ∧ g i ∈ V j := by
    obtain ⟨j,hj,m⟩ := (h (c i)).rep _ (mem_filter.mpr ⟨hi,rfl⟩)
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,m⟩
  have br (i) (hi : i ∈ M) : f.branch t z (g i) = c i := by
    obtain ⟨j,hj,e,m⟩ := rep i hi
    exact (loc _ hj _ m).trans e
  refine ⟨g,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,_,m⟩ := rep i hi
    exact ⟨j,hj,m⟩
  · intro i hi
    obtain ⟨y,s,p,a⟩ := (h (c i)).ball _ (mem_filter.mpr ⟨hi,rfl⟩)
    refine ⟨y,s,p,?_⟩
    intro j hj
    obtain ⟨m,e⟩ := mem_filter.mp hj
    have same := (br j m).symm.trans ((congrArg (f.branch t z) e).trans (br i hi))
    unfold g at e
    rw [same] at e
    exact a j (mem_filter.mpr ⟨mem_filter.mpr ⟨m,same⟩,e⟩)
  intro v y i hi j hj a b
  have same := across_branch loc br hj hi b a
  unfold g
  rw [same]
  apply (h (c i)).unique v y i (mem_filter.mpr ⟨hi,rfl⟩) j (mem_filter.mpr ⟨hj,same⟩)
  · exact a
  unfold Across g at b
  rw [same] at b
  exact b

end
end Voronoi.Anchors
