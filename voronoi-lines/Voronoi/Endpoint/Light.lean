import Voronoi.Endpoint.Branches
import Voronoi.Repetition.Bisection

/-!
# Lists of changes of rank on the way to a chain
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable [Fintype α] [Fintype ι] [Nonempty ι] (g : Grid p) (P : α → Finset ι)
variable {v w : Tag α ι}

/-- Small chains need only remember the changes below the cutoff. -/
def light (d : ℕ) (v : Tag α ι) := g.levels.filter fun t => g.Good P v ∧
  g.rank P v.1 (t-1) (ref v) < g.rank P v.1 t (ref v) ∧
  (tier v.2 < d → g.rank P v.1 (t-1) (ref v) < d)

theorem light_valid (d : ℕ) : Valid (g.light P d) g.levels :=
  fun _ => filter_subset _ _

variable {d h : ℕ}

theorem changed (a : g.Good P v) (q : g.rank P v.1 s (ref v) < g.rank P v.1 t (ref v))
    (p : tier v.2 < d → g.rank P v.1 t (ref v) < d) :
    ∃ r ∈ g.light P d v, s < r ∧ r ≤ t := by
  have l : s ≤ t := le_of_not_ge (fun e => q.not_ge (g.rank_mono P _ _ e))
  obtain ⟨r,x,y,w⟩ := change_exists (fun k => g.rank P v.1 k (ref v)) l q.ne
  have m := g.change_level P (x := v.1) (i := ref v) (t := r) (fun e => w (congrArg tier e))
  exact ⟨r,mem_filter.mpr ⟨m,a,lt_of_le_of_ne (g.rank_mono P _ _ (Nat.sub_le ..)) w,
    fun z => (g.rank_mono P _ _ (Nat.le_trans (Nat.sub_le ..) y)).trans_lt (p z)⟩,x,y⟩

theorem light_bound (v : Tag α ι)
    (b : ∀ t ∈ g.light P d v, g.rank P v.1 (t-1) (ref v) < h) :
    (g.light P d v).card ≤ h := by
  let f := fun t => g.rank P v.1 (t-1) (ref v)
  have st : StrictMonoOn f (↑(g.light P d v) : Set ℕ) := by
    intro i hi j _ t
    exact ((mem_filter.mp hi).2.2.1).trans_le (g.rank_mono P _ _ (by omega))
  exact (card_le_card_of_injOn (t := range h) f (fun t m => mem_range.mpr (b _ m))
    st.injOn).trans_eq (card_range _)

theorem low_light (a : tier v.2 < d) : (g.light P d v).card ≤ d :=
  g.light_bound P v (fun _ m => (mem_filter.mp m).2.2.2 a)

theorem max_light (b : Fintype.card ι ≤ 2^h) (d : ℕ) (v : Tag α ι) :
    (g.light P d v).card ≤ h := by
  apply g.light_bound
  intro t m
  have a := (mem_filter.mp m).2.2.1
  apply a.trans_le
  have x := Nat.log_mono_right (b := 2)
    ((card_le_univ (g.bin P v.1 t (ref v))).trans b)
  rw [Nat.log_pow (by decide : 1 < 2)] at x
  exact x

theorem light_bad (v : Tag α ι) (d : ℕ) (s : ¬g.Good P v) : g.light P d v = ∅ := by
  by_contra! h
  obtain ⟨t,m⟩ := h
  exact s (mem_filter.mp m).2.1

end Grid

end
end Voronoi.Endpoint
