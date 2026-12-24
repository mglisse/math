import Voronoi.Clusters.Minimum

/-!
# Geometry after deleting the isolated label
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

structure Cut (S : Sample R3 χ) (K η : ℝ) (i : Finset S.label) (x y z : S.label)
    : Prop extends Minimum S i x y where
  mem : z ∈ i
  tiny : K*ShortPairs.length S i x y ≤ η*S.d i
  cap : 1000000000*(2*K)^2*η ≤ 1
  big : 1 ≤ K
  rest : ∀ u ∈ i.erase z, ∀ v ∈ i.erase z,
    ShortPairs.length S i u v ≤ K*ShortPairs.length S i x y

namespace Cut

variable (b : Cut S K η i x y z)
include b

theorem upper : 1000000000*(2*K)^2*(K*ShortPairs.length S i x y) ≤ S.d i := by
  linarith only [mul_le_mul_of_nonneg_left b.tiny
    (by positivity : 0 ≤ 1000000000*(2*K)^2),
    mul_le_mul_of_nonneg_right b.cap (S.positive_d i b.hit.mem).le]

theorem short : 2*(K*ShortPairs.length S i x y) < S.d i := by
  have v := mul_pos (one_pos.trans_le b.big) (length_pos b.hit)
  have g : (3:ℝ) ≤ 1000000000*(2*K)^2 := by nlinarith only [b.big]
  linarith only [v,mul_le_mul_of_nonneg_right g v.le,b.upper]

theorem far (h : u ∈ i) (d : u ≠ z) : S.d i ≤ 2*ShortPairs.length S i u z := by
  obtain ⟨v,m,f⟩ := Travel.distant b.hit.mem u
  change _ ≤ 2*ShortPairs.length S i u v at f
  by_cases e : v = z
  · rwa [e] at f
  linarith only [f,b.short,b.rest u (mem_erase.mpr ⟨d,h⟩) v (mem_erase.mpr ⟨e,m⟩)]

theorem ends : x ∈ i.erase z ∧ y ∈ i.erase z := by
  have h : 2*ShortPairs.length S i x y < S.d i :=
    lt_of_le_of_lt (by linarith only [le_mul_of_one_le_left (length_pos b.hit).le b.big]) b.short
  constructor
  · refine mem_erase.mpr ⟨?_,b.hit.left⟩
    rintro rfl
    have e := b.far b.hit.right b.hit.ne.symm
    rw [length_comm] at e
    exact h.not_ge e
  refine mem_erase.mpr ⟨?_,b.hit.right⟩
  rintro rfl
  exact h.not_ge (b.far b.hit.left b.hit.ne)

theorem close (e : S.Hit i u v) (mu : u ∈ i.erase z) (mv : v ∈ i.erase z) :
    dist (S.Q i u) (S.Q i x) ≤ 2*ShortPairs.length S i u v := by
  rw [← length_dist]
  have h := length_pos e
  have small : ∀ w ∈ ({x,y} : Finset S.label),
      ShortPairs.length S i w x ≤ ShortPairs.length S i u v := by
    intro w f
    rcases mem_insert.mp f with rfl|a
    · simpa only [ShortPairs.length,sub_self,norm_zero] using h.le
    rw [mem_singleton.mp a,length_comm]
    exact b.least e
  by_cases a : u ∈ ({x,y} : Finset S.label)
  · linarith only [small u a,h]
  have r : v ∈ ({x,y} : Finset S.label) := by
    by_contra f
    have w : ({u,v,x,y} : Finset S.label).card = 4 := by
      simp [a,f,e.ne,b.hit.ne]
    have s : ({u,v,x,y} : Finset S.label) ⊆ i.erase z := by
      intro t g
      simp only [mem_insert,mem_singleton] at g
      rcases g with rfl|rfl|rfl|rfl
      · exact mu
      · exact mv
      · exact b.ends.1
      exact b.ends.2
    have k := card_le_card s
    rw [card_erase_of_mem b.mem,S.s.size i b.hit.mem,w] at k
    have := S.small
    omega
  linarith only [small v r,triangle S i u v x]

end Cut

end
end Voronoi.Clusters
