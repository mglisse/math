import Voronoi.Local.Ranks

/-!
# The local comparison needed after four or six steps
-/

namespace Voronoi.Local

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {A : Finset α} {i j k l u v z : α} {x y : β}
variable {d t : α → ℝ} {C : α → Finset β} {r : α → ℕ} {a b n : ℕ}

structure Tree (A : Finset α) (d t : α → ℝ) (C : α → Finset β) : Prop where
  start : ∀ i ∈ A, d i < t i
  nonempty : ∀ i ∈ A, (C i).Nonempty
  nest : ∀ i ∈ A, ∀ j ∈ A, ∀ {x}, x ∈ C i → x ∈ C j → d i ≤ d j → C i ⊆ C j

namespace Tree
variable (p : Tree A d t C)
include p

theorem increase (mi : i ∈ A) (q : Above d t C i j) : d i < d j :=
  (p.start _ mi).trans_le q.1

theorem separated (h : Ranks A d t C r) (mi : i ∈ A) (mj : j ∈ A)
    (hi : x ∈ C i) (hj : x ∈ C j) (e : r i = r j) : d j < t i := by
  by_contra! deny
  exact (h.rise _ mi _ mj ⟨deny,p.nest _ mi _ mj hi hj
    ((p.start _ mi).le.trans deny)⟩).ne e.symm

/-- Only one local comparison, at the second step of the chain, is needed. -/
theorem skip (h : Ranks A d t C r) (K : ℝ) (pk : 0 < K)
    (gap : ∀ i ∈ A, ∀ j ∈ A, d i < d j → K*d i < d j)
    (ord : ∀ i ∈ A, ∀ j ∈ A, C i ⊆ C j → d i < d j → t i ≤ K*t j)
    (mi : i ∈ A) (mj : j ∈ A) (ml : l ∈ A) (hi : x ∈ C i) (hx : x ∈ C l)
    (hy : y ∈ C l) (hj : y ∈ C j) (small : d l ≤ t i) (e : r j+4 ≤ r i) :
    ∃ a ∈ A, t i ≤ d a ∧ d a < d j := by
  obtain ⟨a,ma,u,ea⟩ := h.next _ mi (by omega)
  obtain ⟨b,mb,v,eb⟩ := h.next _ ma (by omega)
  obtain ⟨c,mc,w,ec⟩ := h.next _ mb (by omega)
  obtain ⟨k,mk,z,ek⟩ := h.next _ mc (by omega)
  refine ⟨a,ma,u.1,?_⟩
  by_contra! deny
  have near := p.nest _ ml _ ma hx (u.2 hi) (small.trans u.1)
  have w₀ := deny.trans_lt (p.increase ma v)
  have f := p.nest _ mj _ mb hj (v.2 (near hy)) w₀.le
  have s := (ord _ mj _ mb f w₀).trans (mul_le_mul_of_nonneg_left w.1 pk.le)
  have q := s.trans_lt (gap _ mc _ mk (p.increase mc z))
  have g := h.rise _ mj _ mk ⟨q.le,f.trans (w.2.trans z.2)⟩
  omega

/-- Two intervening intervals suffice. The second and fourth successors
would have to lie in the same long interval, with a gap in between. -/
theorem skip_six (h : Ranks A d t C r) (K : ℝ) (pk : 0 < K)
    (gap : ∀ i ∈ A, ∀ j ∈ A, d i < d j → K*d i < d j)
    (ord : ∀ i ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ k ∈ A, C i ⊆ C b → d i < d b →
      Above d t C b c → Above d t C c k → t i ≤ K*t k)
    (mi : i ∈ A) (mj : j ∈ A) (ml : l ∈ A) (hi : x ∈ C i) (hx : x ∈ C l)
    (hy : y ∈ C l) (hj : y ∈ C j) (small : d l ≤ t i) (e : r j+6 ≤ r i) :
    ∃ a ∈ A, t i ≤ d a ∧ d a < d j := by
  obtain ⟨a,ma,u,ea⟩ := h.next _ mi (by omega)
  obtain ⟨b,mb,v,eb⟩ := h.next _ ma (by omega)
  obtain ⟨c,mc,w,ec⟩ := h.next _ mb (by omega)
  obtain ⟨k,mk,z,ek⟩ := h.next _ mc (by omega)
  obtain ⟨m,mm,y₁,em⟩ := h.next _ mk (by omega)
  obtain ⟨n,mn,y₂,en⟩ := h.next _ mm (by omega)
  refine ⟨a,ma,u.1,?_⟩
  by_contra! deny
  have near := p.nest _ ml _ ma hx (u.2 hi) (small.trans u.1)
  have w₀ := deny.trans_lt (p.increase ma v)
  have f := p.nest _ mj _ mb hj (v.2 (near hy)) w₀.le
  have s := (ord _ mj _ mb _ mc _ mk f w₀ w z).trans (mul_le_mul_of_nonneg_left y₁.1 pk.le)
  have q := s.trans_lt (gap _ mm _ mn (p.increase mm y₂))
  have g := h.rise _ mj _ mn ⟨q.le,f.trans (w.2.trans (z.2.trans (y₁.2.trans y₂.2)))⟩
  omega

end Tree

structure Layers (A : Finset α) (d t : α → ℝ) (C : α → Finset β) (r : α → ℕ)
    (E : α → α → Prop) : Prop extends Tree A d t C where
  together : ∀ i ∈ A, ∀ j ∈ A, ∀ {x}, x ∈ C i → x ∈ C j → r i = r j → d j ≤ t i
  bridge : ∀ i ∈ A, ∀ j ∈ A, ∀ l ∈ A, ∀ {x y}, x ∈ C i → x ∈ C l → y ∈ C l →
    y ∈ C j → d l ≤ t i → r j < r i → E i j

theorem Tree.layers (p : Tree A d t C) (h : Ranks A d t C r) (K : ℝ) (pk : 0 < K)
    (gap : ∀ i ∈ A, ∀ j ∈ A, d i < d j → K*d i < d j)
    (ord : ∀ i ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ k ∈ A, C i ⊆ C b → d i < d b →
      Above d t C b c → Above d t C c k → t i ≤ K*t k)
    {E : α → α → Prop} (step : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, t i ≤ d k → d k < d j → E i j)
    {B : Finset α} (b : B ⊆ A) (eq : ∀ i ∈ B, ∀ j ∈ B, r i % 6 = r j % 6) :
    Layers B d t C r E := by
  refine ⟨⟨fun _ m => p.start _ (b m),fun _ m => p.nonempty _ (b m),
    fun _ m _ l => p.nest _ (b m) _ (b l)⟩,
    fun _ m _ l _ x y e => (p.separated h (b m) (b l) x y e).le,?_⟩
  intro i mi j mj l ml _ _ hi hx hy hj sm e
  have := eq _ mi _ mj
  obtain ⟨k,mk,v⟩ := p.skip_six h K pk gap ord (b mi) (b mj) (b ml) hi hx hy hj sm (by omega)
  exact step _ (b mi) _ (b mj) _ mk v.1 v.2

theorem Layers.apart {E : α → α → Prop} (p : Layers A d t C r E)
    (mi : i ∈ A) (mj : j ∈ A) (hi : x ∈ C i) (hj : x ∈ C j) (e : r j < r i) : E i j :=
  p.bridge _ mi _ mj _ mi hi hi hi hj (p.start _ mi).le e

end
end Voronoi.Local
