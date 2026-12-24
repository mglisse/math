import Voronoi.Branches.Times

/-!
# Storage in one traversal with a strict lower endpoint
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

variable {H : α × α → Finset γ} {out : γ → α → Finset α}

/-- An interval start strictly above the top gives one direction
all the way down to the bottom. Starts at a tie remain points. -/
def Reader (g : ι → Finset α) (p q : ι → γ) (w : γ → δ)
    (H : α × α → Finset γ) (out : γ → α → Finset α) :=
  ∀ ⦃i e⦄, e ∈ two (g i) → ∃ a ∈ H e, w a ≤ w (q i) ∧ (w a < w (p i) →
    ∃ x y, (e = (x,y) ∨ e = (y,x)) ∧ ∀ z, w a < w z → w z ≤ w (q i) → y ∈ out z x)

variable [LinearOrder ι] {l : ι → ι} {E : α × α → Finset ι}

def table (w : γ → δ) (q : ι → γ) (f : Flow E C D) (a : γ) (x : α) :=
  (next w q a).biUnion fun t => f.out t x

omit [Fintype γ] [PartialOrder γ] in
theorem table_size (w : γ → δ) (q : ι → γ) (f : Flow E C D) (a : γ) (x : α) :
    (table w q f a x).card ≤ 4*D := by
  refine (Storage.union_card_le _ _ fun t _ => f.out_size t x).trans ?_
  exact (Nat.mul_le_mul_right _ (next_size w q a)).trans_eq (one_mul _)

open Spans
omit [Fintype γ] [PartialOrder γ] in
theorem starts (h : Times p q w l) (f : Flow E C D)
    (u : 1 ≤ 2*f.live x y t) (b : l i ≤ t) (d : t ≤ i)
    (m : ¬Meets l (ends f x y) i) :
    ∃ a ∈ (ends f x y).image q, w a ≤ w (q i) ∧
      ∀ z, w a < w z → w z ≤ w (q i) → y ∈ table w q f z x := by
  let j := f.first x y t
  have slot : j ∈ f.slots x y := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,u⟩)
  have last : i ≤ Spans.last f x y j := le_of_not_gt fun s =>
    m ⟨_,mem_union_right _ (mem_image_of_mem _ slot),b.trans (le_last f u),s.le⟩
  have ji : j ≤ i := (f.first_le _ _ _).trans d
  refine ⟨q j,mem_image_of_mem q (mem_union_left _ slot),h.ordered ji,?_⟩
  intro z lz uz
  obtain ⟨a,ma,v,r⟩ := h.reach lz uz
  exact mem_biUnion.mpr ⟨a,ma,active f u v (r.trans last)⟩

omit [Fintype γ] [PartialOrder γ] in
theorem read (h : Times p q w l) (f : Flow E C D) (z : Visits g l E) :
    Reader g p q w (fun e => (points f e).image q) (table w q f) := by
  intro i e m
  by_cases b : Meets l (points f e) i
  · obtain ⟨j,r,d,u⟩ := b
    refine ⟨q j,mem_image_of_mem q r,h.ordered u,fun t => ?_⟩
    exact (t.not_ge ((h.start i).trans (h.ordered d))).elim
  obtain ⟨t,a,r,u⟩ := z.hit m
  have yes : 1 ≤ f.live e.1 e.2 t + f.live e.2 e.1 t := f.enough _ _ _ a
  by_cases lft : 1 ≤ 2*f.live e.1 e.2 t
  · have no : ¬ Meets l (ends f e.1 e.2) i := by
      rintro ⟨j,t',d⟩
      exact b ⟨j,mem_union_left _ t',d⟩
    obtain ⟨y,v,d,s⟩ := starts h f lft r u no
    exact ⟨y,(image_subset_image (f:=q) subset_union_left) v,d,fun _ => ⟨_,_,.inl rfl,s⟩⟩
  have rt : 1 ≤ 2*f.live e.2 e.1 t := by linarith
  have no : ¬ Meets l (ends f e.2 e.1) i := by
    rintro ⟨j,t',d⟩
    exact b ⟨j,mem_union_right _ t',d⟩
  obtain ⟨y,v,d,s⟩ := starts h f rt r u no
  exact ⟨y,(image_subset_image (f:=q) subset_union_right) v,d,fun _ => ⟨_,_,.inr rfl,s⟩⟩

end
end Voronoi.Branches
