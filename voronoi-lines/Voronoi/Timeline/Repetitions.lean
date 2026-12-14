import Voronoi.Timeline.Blocks

/-!
# A global pair has one more occurrence outside its block
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

theorem Limit.contract (l : Limit E A b D) (g : Blocks T U z)
    (a : Inside E A T) : Limit E (contract z A) b D := by
  rintro F sub ⟨x,m,h⟩
  have y (i) (e : F) : ∃ t ∈ A e, z t = x i e := mem_image.mp (m i e)
  choose y my eq using y
  refine l F sub ⟨y,my,?_⟩
  intro i j ij e f
  apply g.less (a _ (sub e.2) (my i e)) (a _ (sub f.2) (my j f))
  rw [eq,eq]
  exact h i j ij e f

def prior (A : α × α → Finset ι) (z : ι → κ) (j : κ) (e : α × α) :=
  ∃ x ∈ A e, z x < j

def afterBlock (A : α × α → Finset ι) (z : ι → κ) (j : κ) (e : α × α) :=
  ∃ x ∈ A e, j < z x

def multiple (A : α × α → Finset ι) (z : ι → κ) (e : α × α) :=
  ∃ x ∈ A e, ∃ y ∈ A e, z x < z y

theorem before_limit (l : Limit E A (b+1) D) (g : Blocks T U z)
    (a : Inside E A T) (sub : F ⊆ E) (j : κ) (p : ∀ e ∈ F, prior A z j e) :
    Limit F (withinBlock z j A) b D := by
  rintro H h ⟨x,m,r⟩
  have y (e : H) : ∃ t ∈ A e, z t < j := p e (h e.2)
  choose y my eq using y
  have q (i) (e : H) : x i e ∈ A e ∧ z (x i e) = j := mem_part.mp (m i e)
  refine l H (h.trans sub) ⟨Fin.cons y x,?_,?_⟩
  · intro i e
    cases i using Fin.cases
    · exact my e
    · simpa only [Fin.cons_succ] using (q _ e).1
  intro i k ik e f
  cases k using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ ik).elim
  | succ k =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact g.less (a _ (sub (h e.2)) (my e)) (a _ (sub (h f.2)) (q k f).1)
        ((eq e).trans_eq (q k f).2.symm)
    | succ i =>
      simp only [Fin.cons_succ]
      exact r i k (Fin.succ_lt_succ_iff.mp ik) e f

theorem after_limit (l : Limit E A (b+1) D) (g : Blocks T U z)
    (a : Inside E A T) (sub : F ⊆ E) (j : κ) (p : ∀ e ∈ F, afterBlock A z j e) :
    Limit F (withinBlock z j A) b D := by
  rintro H h ⟨x,m,r⟩
  have y (e : H) : ∃ t ∈ A e, j < z t := p e (h e.2)
  choose y my eq using y
  have q (i) (e : H) : x i e ∈ A e ∧ z (x i e) = j := mem_part.mp (m i e)
  refine l H (h.trans sub) ⟨Fin.lastCases (motive:=fun _ => H → ι) y x,?_,?_⟩
  · intro i e
    cases i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using my e
    | cast i => simpa only [Fin.lastCases_castSucc] using (q i e).1
  intro i k ik e f
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) ik).elim
  | cast i =>
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
      exact g.less (a _ (sub (h e.2)) (q i e).1) (a _ (sub (h f.2)) (my f))
        ((q i e).2.trans_lt (eq f))
    | cast k =>
      simp only [Fin.lastCases_castSucc]
      exact r i k (Fin.castSucc_lt_castSucc_iff.mp ik) e f

end
end Voronoi.Timeline
