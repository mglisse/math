import Voronoi.Exposure.Loss
import Voronoi.Exponent.ChartContacts

/-!
# Testing a fixed graph on the common perturbed lines
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {q : ℕ} {safe : Safety S} {G : TestGraph S q} {e : G.edge}

/-- These sites are used only for the strict comparisons. The
original sample retains the records, steps and geometric choices. -/
def Good.sites (g : Good Y safe) : Sample R3 where
  label := S.label
  positive := S.positive
  L := Y.1
  sites := g.skew
  k := S.k
  pk := S.pk
  small := S.small
  M := ∅
  s := ⟨S.X,S.r,S.d,S.color,by simp,by simp,by simp,trivial⟩

def Good.move (g : Good Y safe) (G : TestGraph S q) : TestGraph g.sites q where
  I := G.I
  J := G.J
  edge := G.edge
  i := G.i
  j := G.j
  l := G.l
  m := G.m
  usedL := G.usedL
  usedR := G.usedR
  simple := G.simple
  capL := G.capL
  capR := G.capR
  roles := G.roles
  left := G.left
  right := G.right

def labels (G : TestGraph S q) := Finset.univ.image G.i ∪ Finset.univ.image G.j

def cap (q : ℕ) := (9*q+6)+(9*q+6)

theorem labels_size (G : TestGraph S q) : (labels G).card ≤ cap q := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_)
    (card_image_le.trans ?_))
  · rw [card_univ]; exact G.capL
  · rw [card_univ]; exact G.capR

theorem mem_left (G : TestGraph S q) (i : G.I) : G.i i ∈ labels G :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

theorem mem_right (G : TestGraph S q) (j : G.J) : G.j j ∈ labels G :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ j))

theorem on_edge (G : TestGraph S q) (e : G.edge) {D : Finset S.label → Prop}
    (c : Clear S (labels G) D) (t : D W) (h : S.Hit W (G.x e) (G.y e)) :
    Available S W (G.x e) (G.y e) (labels G) := by
  refine c W t _ _ h (mem_left _ _) (mem_right _ _) ?_
  intro k hk
  rcases mem_union.mp hk with m|m
  · obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact .inl (G.left _ _)
  · obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact .inr (G.right _ _)

def point (Y : Layout S) (G : TestGraph S q) (W : Finset S.label) (e : G.edge) :=
  Y.2 (W,G.x e,G.y e,labels G)

theorem Good.win (g : Good Y safe)
    (a : Available S W (G.x e) (G.y e) (labels G)) :
    Mixed.Win (g.move G).A (g.move G).B (G.l e) (G.m e) (point Y G W e) := by
  have p := g.pair a
  exact ⟨p.tie,fun i n => p.strict _ (mem_left G i) (G.i.injective.ne n.symm) (G.distinct _ _),
    fun j n => (p.strict _ (mem_right G j) (G.distinct _ _).symm
      (G.j.injective.ne n.symm)).trans_eq p.tie⟩

theorem Good.both (g : Good Y safe) (s : Scale R3)
    (a : Available S W (G.x e) (G.y e) (labels G)) :
    Local.Both s (g.move G).A (g.move G).B (G.l e) (G.m e) (s.chart (point Y G W e)) := by
  have w := g.win (G:=G) (e:=e) a
  have p := pow_pos s.pos 2
  have eq (b : Site R3) : s.f b (s.chart (point Y G W e)) = b.score (point Y G W e)/s.D^2 := by
    rw [Scale.f,s.physical_chart]
  refine ⟨by rw [eq,eq,w.tie],?_,?_⟩
  · intro j ne
    rw [eq,eq]
    exact div_lt_div_of_pos_right (w.left _ ne) p
  · intro j ne
    rw [eq,eq]
    exact div_lt_div_of_pos_right (w.right _ ne) p

end
end Voronoi.Exposure
