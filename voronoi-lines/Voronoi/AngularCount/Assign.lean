import Voronoi.AngularCount.Active

/-!
# An endpoint and two bits recover the whole edge
-/

namespace Voronoi.AngularCount

open Finset Exponent Exponent.Count Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β : Type} {m n h k q l : ℕ} {a b c d t x y z : α} {E : Finset (α × α)}
variable {r : α → ℕ} {w : α → α → ℝ} {p u : α → ℝ} {s v J : ℝ}
variable {F : α → α → Prop} {left : α → Prop}

/-- Charge the two extreme edges to their own left label. Otherwise
record an endpoint whose time separates this edge from all smaller ones. -/
def Claim (E : Finset (α × α)) (p : α → ℝ) (r : α → ℕ) (w : α → α → ℝ) (J : ℝ)
    (c b y : α) : Bool × Bool → Prop
  | (false,false) => y = c ∧ ∀ d, (c,d) ∈ E → w c b ≤ w c d
  | (false,true) => y = c ∧ ∀ d, (c,d) ∈ E → w c d ≤ w c b
  | (true,bit) =>
    let s := atTime p (lastTime E p w) y bit
    Precedes (Vert E) r p (lastTime E p w) c y s ∧ s < J*w c b ∧
      ∀ d, (c,d) ∈ E → w c d < w c b → J*w c d < s

variable (q' : Rules F p r w J) (sub : ∀ e ∈ E, F e.1 e.2)
include q' sub

theorem assign (m : (c,b) ∈ E) :
    ∃ y ∈ Vert E, ∃ bit, Claim E p r w J c b y bit := by
  have v : c ∈ Vert E := mem_union_left _ (mem_image_of_mem Prod.fst m)
  by_cases small : ∀ d, (c,d) ∈ E → w c b ≤ w c d
  · exact ⟨c,v,(false,false),rfl,small⟩
  by_cases large : ∀ d, (c,d) ∈ E → w c d ≤ w c b
  · exact ⟨c,v,(false,true),rfl,large⟩
  push Not at small large
  let U := E.filter fun e => e.1 = c ∧ w c e.2 < w c b
  obtain ⟨z,k,h⟩ := small
  obtain ⟨⟨a,d⟩,hd,best⟩ :=
    exists_max_image U (fun e => w c e.2)
      ⟨(c,z),mem_filter.mpr ⟨k,rfl,h⟩⟩
  obtain ⟨g,e,l⟩ := mem_filter.mp hd
  change a = c at e
  subst a
  obtain ⟨y,f,i,t,j⟩ := event q' sub m g l large
  refine ⟨y,f,(true,i),j,t.2,?_⟩
  intro x mx lt
  have ge : w c x ≤ w c d :=
    best (c,x) (mem_filter.mpr ⟨mx,rfl,lt⟩)
  exact (mul_le_mul_of_nonneg_left ge (zero_le_one.trans q'.big)).trans_lt t.1

theorem recover {x' : α} {i : Bool × Bool} (m : (c,b) ∈ E) (n : (a,d) ∈ E)
    (l : Claim E p r w J c b x' i) (h : Claim E p r w J a d x' i) :
    (c,b) = (a,d) := by
  rcases i with ⟨_|_,i⟩
  · cases i <;> simp only [Claim] at l h <;> obtain rfl : c = a := l.1.symm.trans h.1
    · exact Prod.ext rfl (ties q' (sub _ m) (sub _ n) (le_antisymm (l.2 _ n) (h.2 _ m)))
    · exact Prod.ext rfl (ties q' (sub _ m) (sub _ n) (le_antisymm (h.2 _ m) (l.2 _ n)))
  simp only [Claim] at l h
  obtain rfl : c = a := unique q'.inj l.1 h.1
  refine Prod.ext rfl (ties q' (sub _ m) (sub _ n) ?_)
  exact le_antisymm (le_of_not_gt fun t => (l.2.2 _ n t).not_ge h.2.1.le)
    (le_of_not_gt fun t => (h.2.2 _ m t).not_ge l.2.1.le)

end
end Voronoi.AngularCount
