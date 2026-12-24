import Voronoi.Branches.Tree

/-!
# Replacing ordered nodes by the ordered list of actual mark times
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

def Steps (g : ι → Finset α) (p q : ι → γ) (w : γ → δ) (m D : ℕ) :=
  ∀ E : Finset (α × α), ∀ r : Fin m → E → ι,
    (∀ i e, e.val ∈ two (g (r i e))) →
    (∀ i j, i < j → ∀ e f, w (q (r i e)) < w (p (r j f))) → Timeline.Cheap E D

variable [LinearOrder ι] {l : ι → ι}

/-- The chosen time interval need only reproduce strict gaps, and all
nodes between its ends lie between the corresponding values. -/
structure Times (p q : ι → γ) (w : γ → δ) (l : ι → ι) : Prop where
  low : ∀ i, l i ≤ i
  ordered : Monotone (w ∘ q)
  start : ∀ i, w (p i) ≤ w (q (l i))
  before : ∀ ⦃i j⦄, j < l i → w (q j) < w (p i)

omit [Fintype γ] [PartialOrder γ] [LinearOrder ι] in
theorem arrange (p q : ι → γ) (w : γ → δ) (h : ∀ i, w (p i) ≤ w (q i)) :
    ∃ (_ : LinearOrder ι) (l : ι → ι), Times p q w l := by
  let r (i : ι) := toLex (w (q i), Fintype.equivFin ι i)
  have inj : Function.Injective r := fun _ _ e =>
    (Fintype.equivFin ι).injective (congrArg (fun z => (ofLex z).2) e)
  letI : LinearOrder ι := LinearOrder.lift' r inj
  have ord : Monotone (w ∘ q) := by
    intro i j e
    by_contra! no
    exact e.not_gt (show r j < r i from Prod.Lex.lt_iff.mpr (.inl no))
  let T i := univ.filter fun j => w (p i) ≤ w (q j)
  have here (i) : i ∈ T i := mem_filter.mpr ⟨mem_univ _,h i⟩
  let l i := (T i).min' ⟨i,here i⟩
  have first (i) : l i ∈ T i := min'_mem _ _
  refine ⟨inferInstance,l,fun t => min'_le _ _ (here t),ord,
    fun i => (mem_filter.mp (first i)).2,?_⟩
  intro i j lt
  have ma (m : j ∈ T i) : l i ≤ j := min'_le _ _ m
  exact lt_of_not_ge fun y => lt.not_ge (ma (mem_filter.mpr ⟨mem_univ _,y⟩))

omit [Fintype ι] [Fintype γ] [PartialOrder γ] in
theorem Times.outer (h : Times p q w l) (test : Steps g p q w m D) :
    Spans.Outer g l m D :=
  fun E r x y => test E r x fun i j lt e f => h.before (y i j lt e f)

/-- Between two values, query the first mark reaching the given value.
There is no need to separate ties among the nodes. -/
def next (w : γ → δ) (q : ι → γ) (a : γ) : Finset ι :=
  let T := univ.filter fun i => w a ≤ w (q i)
  if ne : T.Nonempty then {T.min' ne} else ∅

omit [Fintype γ] [PartialOrder γ] in
theorem next_size (w : γ → δ) (q : ι → γ) (a : γ) : (next w q a).card ≤ 1 := by
  dsimp only [next]
  split <;> simp

omit [Fintype γ] [PartialOrder γ] in
theorem Times.reach (h : Times p q w l) (x : w (q j) < w a) (y : w a ≤ w (q i)) :
    ∃ t ∈ next w q a, j ≤ t ∧ t ≤ i := by
  let T := univ.filter fun i => w a ≤ w (q i)
  have m : i ∈ T := mem_filter.mpr ⟨mem_univ _,y⟩
  have ne : T.Nonempty := ⟨i,m⟩
  let t := T.min' ne
  have n : t ∈ T := min'_mem _ _
  refine ⟨t,by simp [next,show (univ.filter fun i => w a ≤ w (q i)).Nonempty from ne,t,T],
    le_of_not_gt fun z => ?_,min'_le _ _ m⟩
  exact x.not_ge ((mem_filter.mp n).2.trans (h.ordered z.le))

end
end Voronoi.Branches
