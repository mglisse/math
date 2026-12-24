import Voronoi.Recursive.Routes

/-!
# Windows whose two proposals use different thresholds
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {q₀ j₀ : ℕ}

open Agreement
open Fork
variable {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)}

variable [Nonempty ι] [Fintype α] [Fintype ι]

def Window (g : Grid p) (A : α × α → Finset ι) (P : α → Finset ι)
    (d t : ℕ) (z : Tag α ι × Tag α ι) (c : Cuts.Block) :=
  c.lo ∈ proposals g P d z.1 ∧ c.hi ∈ proposals g P t z.2 ∧
    ∃ t ∈ g.levels, g.mark A z t ∧ Timeline.index g.levels t = c.hit

theorem intervals (m : Ready F P d u z) (m' : Ready F P t u z) (a : 2*n ≤ F.count (grade P) u) :
    ∃ f : ℕ → Cuts.Block, Cuts.Ordered f n ∧
      ∀ i < n, Window g A P d t z (f i) ∧ Timeline.index g.levels u.level < (f i).lo := by
  induction n generalizing u with
  | zero =>
    exact ⟨fun _ => ⟨0,0,0,le_rfl,le_rfl⟩,by simp [Cuts.Ordered],by simp⟩
  | succ n ih =>
    obtain ⟨v,x,y,j,c⟩ := Plot.predecessor m.mem
      (show 2*n+1 < F.count (grade P) u by omega)
    have mv := m.ascend x.le y
    obtain ⟨w,p,r,s,t'⟩ := Plot.predecessor mv.mem
      (show 2*n < F.count (grade P) v by omega)
    obtain ⟨i,a1,i1,i2⟩ := m.propose x.le y j false
    obtain ⟨k,a2,k1,k2⟩ := (m'.ascend x.le y).propose p.le r s true
    let B : Cuts.Block := ⟨i,Timeline.index g.levels v.level,k,i2,k1.le⟩
    have q : Window g A P d t z B := ⟨a1,a2,v.level,v.mem_levels,mv.see.mark,rfl⟩
    obtain ⟨f,o,h⟩ := ih (mv.ascend p.le r) ((m'.ascend x.le y).ascend p.le r) t'
    let F' : ℕ → Cuts.Block := fun i => Nat.casesOn i B f
    refine ⟨F',?_,?_⟩
    · rintro (_|i) (_|j) l b
      · omega
      · exact k2.trans_lt (h j (by omega)).2
      · omega
      · exact o i j (by omega) (by omega)
    · rintro (_|i) l
      · exact ⟨q,i1⟩
      obtain ⟨e,z⟩ := h i (by omega)
      exact ⟨e,i1.trans_le (i2.trans (k1.le.trans (k2.trans z.le)))⟩

def options (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) (r h b : ℕ) (c : Tag α ι) :=
  Agreement.words r (2^h) b (proposals g P (f (tier c.2)) c)

theorem permit {f : ℕ → ℕ} (m : Ready F P (f (tier z.1.2)) u z)
    (n : Ready F P (f (tier z.2.2)) u z)
    (a : 2*Agreement.need r b ≤ F.count (grade P) u) (size : g.levels.card ≤ 2^h) :
    ∃ w ∈ options g P f r h b z.1, w ∈ options g P f r h b z.2 ∧ Fits g A z w := by
  obtain ⟨blocks,x,y⟩ := intervals m n a
  have p (i) (l : i < Agreement.need r b) : (blocks i).lo ∈ proposals g P (f (tier z.1.2)) z.1 ∧
      (blocks i).hi ∈ proposals g P (f (tier z.2.2)) z.2 ∧ (blocks i).hi ≤ 2^h := by
    obtain ⟨a,c,_⟩ := (y _ l).1
    refine ⟨a,c,?_⟩
    obtain ⟨t,t1,e⟩ := mem_image.mp c
    exact (e.symm.trans_lt ((index_lt (g.light_valid P _ _ t1)).trans_le size)).le
  obtain ⟨w,a1,a2,v,k,l⟩ := Agreement.depth blocks x p
  choose t tm r e using fun i => (y (v i) (k i).1).1.2.2
  exact ⟨w,a1,a2,t,fun i => ⟨tm i,r i,(e i).trans_le (k i).2⟩,
    fun i j h => (l i j h).trans_eq (e j).symm⟩

end
end Voronoi.Recursive
