import Voronoi.Postorder.Tokens
import Voronoi.Anchors.Grid
import Voronoi.Orders.Space.Ranks

/-!
# Postorder cells for points which may coincide
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}
variable {F : Finset (Finset α)} {p : α → ℕ} {A B C D : Finset α}
variable {M : α → Finset (Finset α)}
variable {β : Type} [MetricSpace β] {Z : α → β} {E : Finset (α × α)}
variable {c d f g : α} {q : α → α → ℝ}

open Exponent.Spatial Orders.Space

def Near (Z : α → β) (F : Finset (Finset α)) (c d : α) : Prop :=
  ∃ A ∈ F, c ∈ A ∧ d ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, dist (Z x) (Z y) ≤ 512 * dist (Z c) (Z d)

variable (V Z) (G : Anchors.Grid (V.image Z))

def cell (k : ℕ) (x : α) :=
  V.filter fun y => G.point k (Z x) = G.point k (Z y)

def cells :=
  V.powerset.filter fun A => ∃ k x, x ∈ V ∧ A = cell V Z G k x

theorem mem_cell : y ∈ cell V Z G n x ↔ y ∈ V ∧ G.point n (Z x) = G.point n (Z y) :=
  mem_filter

theorem member : A ∈ cells V Z G ↔ ∃ k x, x ∈ V ∧ A = cell V Z G k x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun m => mem_filter.mpr ⟨?_,m⟩⟩
  obtain ⟨k,x,_,rfl⟩ := m
  exact mem_powerset.mpr (filter_subset _ _)

theorem enlarge (mn : m ≤ n) (a : c ∈ cell V Z G m x) (b : c ∈ cell V Z G n y) :
    cell V Z G m x ⊆ cell V Z G n y := by
  intro d u
  obtain ⟨md,v⟩ := (mem_cell V Z G).mp u
  have p := ((mem_cell V Z G).mp a).2
  have h := ((mem_cell V Z G).mp b).2
  exact (mem_cell V Z G).mpr ⟨md,h.trans (G.coarser mn (p.symm.trans v))⟩

theorem tree : ∃ p, Tree V (cells V Z G) p := by
  let L : Partitions (V.image Z) β :=
    ⟨G.point,fun x _ y _ e => by simpa only [G.first] using e,fun t x _ y _ => G.next t x y,G.root⟩
  obtain ⟨p,h⟩ := L.ranks
  refine ⟨p ∘ Z,?_,?_,?_⟩
  · intro A a
    obtain ⟨k,x,m,rfl⟩ := (member V Z G).mp a
    exact ⟨⟨x,(mem_cell V Z G).mpr ⟨m,rfl⟩⟩,filter_subset _ _⟩
  · intro A B a b c u v
    obtain ⟨k,x,_,rfl⟩ := (member V Z G).mp a
    obtain ⟨l,y,_,rfl⟩ := (member V Z G).mp b
    exact (le_total k l).imp (fun s => enlarge V Z G s u v) (fun s => enlarge V Z G s v u)
  · intro A a c d f u v w i j
    obtain ⟨k,x,_,rfl⟩ := (member V Z G).mp a
    obtain ⟨mc,ec⟩ := (mem_cell V Z G).mp u
    obtain ⟨mf,ef⟩ := (mem_cell V Z G).mp w
    have e := h.between k (Nat.zero_le k) (Z c) (mem_image_of_mem Z mc)
      (Z d) (mem_image_of_mem Z v) (Z f) (mem_image_of_mem Z mf) i j (ec.symm.trans ef)
    exact (mem_cell V Z G).mpr ⟨v,ec.trans e⟩

theorem cover (mc : c ∈ V) (md : d ∈ V)
    (a : G.Padded {Z c,Z d} (dist (Z c) (Z d))) : Near Z (cells V Z G) c d := by
  obtain ⟨k,size,eq⟩ := a
  refine ⟨cell V Z G k c,(member V Z G).mpr ⟨k,c,mc,rfl⟩,
    (mem_cell V Z G).mpr ⟨mc,rfl⟩,(mem_cell V Z G).mpr ⟨md,eq _ (by simp) _ (by simp)⟩,?_⟩
  intro x u y v
  obtain ⟨mx,hx⟩ := (mem_cell V Z G).mp u
  obtain ⟨my,hy⟩ := (mem_cell V Z G).mp v
  have sx := G.near k _ (mem_image_of_mem Z mx)
  have sy := G.near k _ (mem_image_of_mem Z my)
  rw [← hx,dist_comm] at sx
  rw [← hy] at sy
  linarith only [size,sx,sy,dist_triangle (Z x) (G.point k (Z c)) (Z y)]

theorem forests (pack : Packing β 8 n) :
    ∃ B : ℕ → Finset (Finset α), (∀ i, ∃ p, Tree V (B i) p) ∧
      ∀ c ∈ V, ∀ d ∈ V, 0 < dist (Z c) (Z d) → ∃ i < n*2+1, Near Z (B i) c d := by
  obtain ⟨L,h⟩ := Anchors.grids pack (V.image Z)
  refine ⟨fun i => cells V Z (L i),fun i => tree V Z (L i),?_⟩
  intro c mc d md p
  have size : width {Z c,Z d} = dist (Z c) (Z d) := by
    refine le_antisymm (width_le p.le ?_) (dist_le (by simp) (by simp))
    intro x a y b
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [dist_comm]
  have sub : {Z c,Z d} ⊆ V.image Z :=
    insert_subset (mem_image_of_mem _ mc) (singleton_subset_iff.mpr (mem_image_of_mem _ md))
  obtain ⟨i,u,v⟩ := h _ sub _ p size
  exact ⟨i,u,cover V Z (L i) mc md v⟩

end
end Voronoi.Postorder
