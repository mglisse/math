import Voronoi.Tickets.Test

/-!
# Using only occupied times to measure the cost of a long traversal
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [LinearOrder τ] {T : Finset τ}

/-- All intermediate positions can query the next occupied time.
The total length of a unary path need never enter the estimate. -/
theorem next_time (n : T.Nonempty) :
    ∃ r : τ → T, ∀ t (v : T), t ≤ v.val → t ≤ (r t).val ∧ r t ≤ v := by
  obtain ⟨x,h⟩ := n
  let A (t : τ) := T.filter (t ≤ ·)
  have ex (t : τ) : ∃ y : T, ∀ v : T, t ≤ v.val → t ≤ y.val ∧ y ≤ v := by
    by_cases q : (A t).Nonempty
    · have a := mem_filter.mp (min'_mem _ q)
      exact ⟨⟨_,a.1⟩,fun v m => ⟨a.2,min'_le _ _ (mem_filter.mpr ⟨v.property,m⟩)⟩⟩
    exact ⟨⟨x,h⟩,fun v m => (q ⟨_,mem_filter.mpr ⟨v.property,m⟩⟩).elim⟩
  choose r u using ex
  exact ⟨r,u⟩

def expand (R : Book α T) (r : τ → T) : Book α τ where
  rows := R.rows.image fun c => (c.1.val,c.2)
  out t := R.out (r t)

variable {r : τ → T}

theorem restore {R : Book α T} (law : ∀ t (v : T), t ≤ v.val → t ≤ (r t).val ∧ r t ≤ v)
    {t : T} {x y : α} (z : R.offers t x y) : (expand R r).offers t.val x y := by
  obtain ⟨a,m,q⟩ := z
  obtain ⟨u,v⟩ := mem_filter.mp m
  refine ⟨(a.1.val,a.2),mem_filter.mpr ⟨mem_image_of_mem (fun c : T × α × α => (c.1.val,c.2)) u,?_⟩,q⟩
  rcases v with l|⟨l,h⟩
  · exact .inl (congrArg Subtype.val l)
  exact .inr ⟨l,fun s w d => h _ (show a.1.val ≤ (r s).val from w.trans (law s t d).1)
    (law s t d).2⟩

variable [Fintype α]

def cells (b h : ℕ) := 16 * (Short.price b h + 1)
def load (b h D : ℕ) := 8 * Rounding.scale ((Short.price b h + 1) * D)

theorem cells_small (b : ℕ) : Small (cells b) :=
  (Small.const _).mul ((Small.price b).add (.const 1))

theorem load_small (b : ℕ) {π : ℕ → ℕ} (a : Small π) :
    Small (fun h => load b h (π h)) :=
  (Small.const _).mul (((Small.const _).mul (((Small.price b).add (.const 1)).mul a)).add
    (Small.const _))

theorem calendar (sz : I.card ≤ 2^h) (_q : 0 < b)
    (one : Unique I p e k b) (test : Recurs I p e k b D) :
    ∃ R : Book α τ, R.rows.card ≤ cells b h * (I.image fun i => (e i,k i)).card ∧
      R.degree (load b h D) ∧ ∀ i ∈ I, R.offers (p i) (e i).1 (e i).2 := by
  rcases I.eq_empty_or_nonempty with z|z
  · subst I
    exact ⟨⟨∅,fun _ _ => ∅⟩,by simp,fun _ _ => Nat.zero_le _,by simp⟩
  let T := I.image p
  obtain ⟨r,l⟩ := next_time (z.image p)
  let t (i : ι) := r (p i)
  have val (i) (m : i ∈ I) : (t i).val = p i := by
    obtain ⟨u,v⟩ := l (p i) ⟨_,mem_image_of_mem p m⟩ le_rfl
    exact le_antisymm v u
  have cmp (i) (m : i ∈ I) (j) (n : j ∈ I) (w : t i < t j) : p i < p j :=
    (val i m).symm.trans_lt (lt_of_lt_of_eq (show (t i).val < (t j).val from w) (val j n))
  have a : Unique I t e k b := by
    intro x y g u v c d f
    apply one x y g u v c d
    intro i j o
    obtain ⟨s,w⟩ := max_lt_iff.mp (f i j o)
    obtain ⟨r₁,r₂⟩ := lt_min_iff.mp s
    obtain ⟨r₃,r₄⟩ := lt_min_iff.mp w
    exact max_lt
      (lt_min (cmp _ (c i).1 _ (c j).1 r₁) (cmp _ (c i).1 _ (d j).1 r₂))
      (lt_min (cmp _ (d i).1 _ (c j).1 r₃) (cmp _ (d i).1 _ (d j).1 r₄))
  have g : Recurs I t e k b D :=
    fun E s m eq tag ord => test E s m eq tag
      (fun i j o u v => cmp _ (m i u) _ (m j v) (ord i j o u v))
  have bound : Fintype.card T ≤ 2^h := by
    rw [Fintype.card_coe]
    exact card_image_le.trans sz
  have pos : 0 < (Short.price b h + 1) * (I.image (mark e k)).card :=
    Nat.mul_pos (Nat.succ_pos _) (card_pos.mpr (z.image _))
  obtain ⟨R,d,u,c⟩ := simultaneous (budget_of_estimate bound
    ((Short.valid b h).larger le_rfl (Nat.le_succ _) (Nat.le_succ _)) (copy_test a g)) pos
  refine ⟨expand R r,card_image_le.trans (d.trans ?_),fun t x => u (r t) x,?_⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (mark_count I e k)
  intro i m
  have j := restore l (c _ _ _ (request e k t m))
  rwa [val i m] at j

end
end Voronoi.Tickets
