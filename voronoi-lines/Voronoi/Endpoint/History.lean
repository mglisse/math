import Voronoi.Endpoint.Bills

/-!
# Turning every two earlier changes into an interval with a split and both proposals
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

def proposals (g : Grid p) (P : α → Finset ι) (d : ℕ) (c : Tag α ι) :=
  (g.light P d c).image (Timeline.index g.levels)

structure Ready (F : Plot (Fork g A)) (P : α → Finset ι) (d : ℕ)
    (u : Fork g A) (z : Tag α ι × Tag α ι) : Prop where
  mem : u ∈ F.nodes
  see : u.Sees z
  good : ∀ a, g.Good P (side a z)
  small : ∀ a, tier (side a z).2 < d → (F.top u).grade P a < d

omit [Fintype α] [Fintype ι] in
theorem ready (q : g.Due A P) (s : Stable F P d) (l : F.Link (grade P) u v) :
    Ready F P d u (v.pair P) := by
  obtain ⟨m,e⟩ := F.segment l.mem l.below.le l.bound
  refine ⟨m,(own_pair q v).higher l.below.le,fun a => ?_,fun a p => ?_⟩
  · rw [pair_side]
    exact own q v a
  · rw [pair_side,score q] at p
    rw [e]
    exact s _ l.mem a p

omit [Fintype α] [Fintype ι] in
theorem Ready.ascend (m : Ready F P d u z) (l : u ≤ v) (r : v ≤ F.top u) :
    Ready F P d v z := by
  obtain ⟨a,e⟩ := F.segment m.mem l r
  exact ⟨a,m.see.higher l,m.good,by rw [e]; exact m.small⟩

theorem Ready.propose (m : Ready F P d u z) (l : u ≤ v) (r : v ≤ F.top u)
    (j : Plot.Jump (grade P) u v) (a : Bool) :
    ∃ i ∈ proposals g P d (side a z), Timeline.index g.levels u.level < i ∧
      i ≤ Timeline.index g.levels v.level := by
  have x := tracks_grade m.see a P
  have y := tracks_grade (m.see.higher l) a P
  obtain ⟨t,t1,p,q⟩ := g.changed P (m.good a) (x.trans_lt ((j a).trans_eq y.symm))
    (fun s => y.trans_lt ((ordered P a r).trans_lt (m.small _ s)))
  have o := g.light_valid P d _ t1
  exact ⟨_,mem_image_of_mem _ t1,index_strict _ u.mem_levels o p,
    (index_strict _).monotoneOn o v.mem_levels q⟩

def Proposal (g : Grid p) (A : α × α → Finset ι) (P : α → Finset ι)
    (d : ℕ) (z : Tag α ι × Tag α ι) (c : Cuts.Block) :=
  c.lo ∈ proposals g P d z.1 ∧ c.hi ∈ proposals g P d z.2 ∧
    ∃ t ∈ g.levels, g.mark A z t ∧ Timeline.index g.levels t = c.hit

theorem Ready.intervals (m : Ready F P d u z) (a : 2*n ≤ F.count (grade P) u) :
    ∃ f : ℕ → Cuts.Block, Cuts.Ordered f n ∧
      ∀ i < n, Proposal g A P d z (f i) ∧ Timeline.index g.levels u.level < (f i).lo := by
  induction n generalizing u with
  | zero =>
    exact ⟨fun _ => ⟨0,0,0,le_rfl,le_rfl⟩,by simp [Cuts.Ordered],by simp⟩
  | succ n ih =>
    obtain ⟨v,x,y,j,c⟩ := Plot.predecessor m.mem
      (show 2*n+1 < F.count (grade P) u by omega)
    have mv := m.ascend x.le y
    obtain ⟨w,p,r,s,t⟩ := Plot.predecessor mv.mem
      (show 2*n < F.count (grade P) v by omega)
    obtain ⟨i,a1,i1,i2⟩ := m.propose x.le y j false
    obtain ⟨k,a2,k1,k2⟩ := mv.propose p.le r s true
    let B : Cuts.Block := ⟨i,Timeline.index g.levels v.level,k,i2,k1.le⟩
    have q : Proposal g A P d z B := ⟨a1,a2,v.level,v.mem_levels,mv.see.mark,rfl⟩
    obtain ⟨f,o,h⟩ := ih (mv.ascend p.le r) t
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

end Fork

end
end Voronoi.Endpoint
