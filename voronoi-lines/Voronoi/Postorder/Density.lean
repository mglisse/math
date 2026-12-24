import Voronoi.Postorder.Gaps

/-!
# The density estimate from the two distance tests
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
variable {G : α → α → Prop} {W : α → α → Finset α}

open Exponent.Spatial

theorem Gaps.restrict (u : Gaps G Z r) {G' : α → α → Prop}
    (sub : ∀ ⦃x y⦄, G' x y → G x y) : Gaps G' Z r where
  pos := fun _ _ e => u.pos (sub e)
  gap := fun _ _ _ a b => u.gap (sub a) (sub b)
  stop := fun _ _ _ _ _ _ a b c d => u.stop (sub a) (sub b) (sub c) (sub d)

theorem Gaps.one (u : Gaps G Z r) (V : Finset α) (c : α) :
    (V.filter (G c)).card ≤ (live V G Z c).card + 1 := by
  let L := live V G Z c
  let D := V.filter (G c) \ L
  have small : D.card ≤ 1 := by
    refine card_le_one.mpr ?_
    have test {d f} (m : d ∈ D) (n : f ∈ D) (ne : d ≠ f)
        (l : dist (Z c) (Z d) ≤ dist (Z c) (Z f)) : False := by
      obtain ⟨md,e⟩ := mem_sdiff.mp m
      obtain ⟨mc,g⟩ := mem_filter.mp md
      obtain ⟨mf,h⟩ := mem_filter.mp (mem_sdiff.mp n).1
      have far := u.gap g h ne l
      exact e (mem_filter.mpr ⟨mc,g,f,mf,h,by linarith only [far,u.pos g]⟩)
    intro d m f n
    by_contra ne
    rcases le_total (dist (Z c) (Z d)) (dist (Z c) (Z f)) with l | l
    · exact test m n ne l
    · exact test n m (Ne.symm ne) l
  have cover : V.filter (G c) ⊆ L ∪ D := by
    intro d md
    by_cases h : d ∈ L
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨md,h⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))

theorem Gaps.single [LinearOrder α] (u : Gaps G Z r) (t : Tree V F p)
    (near : ∀ c ∈ V, ∀ d ∈ V, G c d → Near Z F c d) (size : V.card ≤ n)
    (ends : E ⊆ V ×ˢ V) (sub : ∀ e ∈ E, G e.1 e.2) : E.card ≤ (cost n + 1)*V.card := by
  have pick (c d : α) (mc : c ∈ V) (md : d ∈ V) (e : G c d) : ∃ A ∈ F, c ∈ A ∧ d ∈ A ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (Z x) (Z y) ≤ 512 * dist (Z c) (Z d) := near c mc d md e
  choose! W h using pick
  have fit : Fits V G Z F W := fun c d mc md e => h c d mc md e
  have cover : E ⊆ V.biUnion fun c => (V.filter (G c)).image fun d => (c,d) := by
    rintro ⟨c,d⟩ m
    obtain ⟨mc,md⟩ := mem_product.mp (ends m)
    exact mem_biUnion.mpr ⟨c,mc,mem_image.mpr ⟨d,mem_filter.mpr ⟨md,sub _ m⟩,rfl⟩⟩
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ c ∈ V, ((marks V G Z W c).card + 1) := sum_le_sum fun c mc => by
      rw [fit.number u mc]
      exact card_image_le.trans (u.one V c)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul,one_mul]
      exact Nat.add_le_add_right ((fit.tokens u).count t size) _

def density (D n : ℕ) := (D*2+1)*(cost n + 1)

/-- The hypotheses survive arbitrary deletions of vertices and edges. -/
theorem Gaps.count [LinearOrder α] (u : Gaps G Z r) (pack : Packing β 8 m)
    (size : V.card ≤ n) (ends : E ⊆ V ×ˢ V) (sub : ∀ e ∈ E, G e.1 e.2) :
    E.card ≤ density m n * V.card := by
  obtain ⟨B,h,pad⟩ := forests V Z pack
  let sets (i) := E.filter fun e => Near Z (B i) e.1 e.2
  have cover : E ⊆ (range (m*2+1)).biUnion sets := by
    intro e me
    obtain ⟨a,b⟩ := mem_product.mp (ends me)
    obtain ⟨i,l,q⟩ := pad _ a _ b (u.pos (sub e me))
    exact mem_biUnion.mpr ⟨i,mem_range.mpr l,mem_filter.mpr ⟨me,q⟩⟩
  have bound (i : ℕ) : (sets i).card ≤ (cost n+1)*V.card := by
    obtain ⟨p,t⟩ := h i
    have q : Gaps (fun c d => G c d ∧ Near Z (B i) c d) Z r :=
      u.restrict (fun _ _ f => f.1)
    exact q.single t (fun _ _ _ _ e => e.2) size ((filter_subset _ _).trans ends)
      (fun e a => ⟨sub e (mem_filter.mp a).1,(mem_filter.mp a).2⟩)
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  refine (sum_le_sum fun i _ => bound i).trans ?_
  rw [sum_const,card_range,smul_eq_mul,density,mul_assoc]

end
end Voronoi.Postorder
