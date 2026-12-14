import Voronoi.Exponent.Obstruction

/-!
# From bounded graph exclusions to the mark bound

This combines the graph lemma, the orientation of all classes, the
replication bound and recovery along an ancestor path. A stored pair
may initially be listed in either order. The proof constructs its
orientation, and each incident label pays only for its own classes.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ν κ ι : Type*} [DecidableEq α]

structure Classes (V : Finset α) (G : ν → κ → α → α → Prop)
    (available : ν → α → Finset κ) (q L : ℕ) : Prop where
  graph : ∀ v c, Layers.Simple (G v c)
  excluded : ∀ v c, ¬ Layers.Model (G v c) V q
  budget : ∀ v x, (available v x).card ≤ L
  active : ∀ v c x y, G v c x y → c ∈ available v x

variable {V : Finset α} {G : ν → κ → α → α → Prop}
variable {available : ν → α → Finset κ} {q L X : ℕ}

theorem Classes.orient (h : Classes V G available q L) (px : 1 ≤ X) (size : V.card ≤ X^q) :
    ∃ out : ν → α → Finset α, (∀ v x, (out v x).card ≤ L * (4*(8*X)^3)) ∧
      ∀ v c, ∀ x ∈ V, ∀ y ∈ V, G v c x y → y ∈ out v x ∨ x ∈ out v y := by
  choose o bound cover using fun v c =>
    Layers.orient (h.graph v c) size px (h.excluded v c)
  refine ⟨fun v x => (available v x).biUnion fun c => o v c x,?_,?_⟩
  · intro v x
    exact (Storage.union_card_le _ _ (fun c _ => (bound v c x).1)).trans
      (Nat.mul_le_mul_right _ (h.budget v x))
  · intro v c x hx y hy g
    rcases cover v c x hx y hy g with xy|yx
    · exact Or.inl (mem_biUnion.mpr ⟨c,h.active v c x y g,xy⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨c,h.active v c y x ((h.graph v c).1 g),yx⟩)

abbrev Copy (ν α : Type*) := ν × α × α

def route (out : ν → α → Finset α) (e : Copy ν α) : Copy ν α :=
  if e.2.2 ∈ out e.1 e.2.1 then e else (e.1,e.2.2,e.2.1)

theorem node_route (out : ν → α → Finset α) (e : Copy ν α) : (route out e).1 = e.1 := by
  unfold route
  split <;> rfl

variable [DecidableEq ν] {out : ν → α → Finset α} {A : Finset (Copy ν α)}
variable {anc : ν → Finset ν} {depth : ν → ℕ} {S : Finset α}

/-- Undirected storage data along a mark path. -/
def Stored (V : Finset α) (G : ν → κ → α → α → Prop)
    (anc : ν → Finset ν) (depth : ν → ℕ) (A : Finset (Copy ν α)) (S : Finset α) : Prop :=
  S ⊆ V ∧ Storage.Covers A S ∧
  (∀ e ∈ A, e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2 ∧ ∃ c, G e.1 c e.2.1 e.2.2) ∧
  (∀ e ∈ A, ∀ f ∈ A, depth e.1 ≤ depth f.1 → e.1 ∈ anc f.1)

theorem routed (h : Stored V G anc depth A S)
    (cover : ∀ v c, ∀ x ∈ V, ∀ y ∈ V, G v c x y → y ∈ out v x ∨ x ∈ out v y) :
    Storage.OnPath anc depth out (A.image (route out)) S ∧
    Storage.Covers (A.image (route out)) S := by
  obtain ⟨sub,clique,listed,path⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨x,y,ne,c,g⟩ := listed _ he
    unfold route
    split
    · next a => exact ⟨x,y,ne,a⟩
    · next a => exact ⟨y,x,ne.symm,(cover _ c _ (sub x) _ (sub y) g).resolve_left a⟩
  · intro f hf g hg
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    rw [node_route,node_route]
    exact path e he d hd
  · intro x hx y hy ne
    obtain ⟨e,he,g⟩ := clique x hx y hy ne
    refine ⟨_,mem_image_of_mem (route out) he,?_⟩
    unfold route
    split
    · exact g
    · exact g.symm.imp And.symm And.symm

/-- All four combinatorial estimates with the same copies. Here
k is the number of labels beyond the last pair, one or two for
the application. The hypotheses contain no prescribed orientations
and no extremal graph bound. -/
theorem marks (classes : Classes V G available q L) (px : 1 ≤ X) (size : V.card ≤ X^q)
    (pairs : Finset ι) (family : ι → Finset (Copy ν α))
    (k H B R h r : ℕ) (marks : Finset (Finset α))
    (hB : 0 < B) (tree : ∀ i ∈ pairs, Storage.Replicates B R h r (family i))
    (ha : ∀ v, (anc v).card ≤ H)
    (hm : ∀ S ∈ marks, S.card = k+2 ∧
      ∃ A ⊆ pairs.biUnion family, Stored V G anc depth A S) :
    marks.card ≤ pairs.card * ((R+2)^h * B^(r+1)) *
      ((k+2) * (H * (L * (4*(8*X)^3))))^k := by
  obtain ⟨o,bound,cover⟩ := classes.orient px size
  let copies := (pairs.biUnion family).image (route o)
  have hc : copies.card ≤ pairs.card * ((R+2)^h * B^(r+1)) :=
    card_image_le.trans (Storage.union_card_le pairs family fun i hi =>
      Storage.replication_bound hB (tree i hi))
  refine le_trans (Storage.clique_charge anc depth o k H _ copies marks ha bound ?_)
    (Nat.mul_le_mul_right _ hc)
  intro S hs
  obtain ⟨card,A,sub,g⟩ := hm S hs
  exact ⟨card,_,image_mono (route o) sub,routed g cover⟩

end Voronoi.Exponent.Count
