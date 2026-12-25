import Voronoi.LocalGrid.Path

/-!
# Using alternate intervals to separate consecutive observations
-/

namespace Voronoi.LocalJumps

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork LocalGrid
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

open Recursive (cuts Settled bill watches watches_valid watches_cost ceiling packets)

open Recursive (reduced moments listed intervals)

def words (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) (b : ℕ) (c : Tag α ι) :=
  Repetition.words b ((reduced g P f c).image (Timeline.index g.levels))

def Allowed (g : Grid p) (A : α × α → Finset ι) (P : α → Finset ι)
    (f : ℕ → ℕ) (b : ℕ) (z : Name α ι) :=
  ∃ (X : Fin b → ℕ) (w : Bool → Fin b → ℕ),
    (∀ i, X i ∈ g.levels ∧ g.mark A z (X i)) ∧
    ∀ a, w a ∈ words g P f b (side a z) ∧
      ∀ i j, i < j → Timeline.index g.levels (X i) ≤ w a i ∧
        w a i < Timeline.index g.levels (X j)

theorem permit {f : ℕ → ℕ} (m : Ready F P (f (tier z.1.2)) u z)
    (n : Ready F P (f (tier z.2.2)) u z)
    (a : 4*b ≤ F.count (grade P) u) : Allowed g A P f b z := by
  obtain ⟨B,h,t⟩ := intervals (n:=2*b) m n (by omega)
  choose X mem mark e using fun i : Fin b => (t (2*i.val) (by omega)).1.2.2
  let w := fun a (i : Fin b) => side a ((B (2*i.val+1)).lo,(B (2*i.val+1)).hi)
  refine ⟨X,w,fun i => ⟨mem i,mark i⟩,fun a => ⟨Repetition.mem_words.mpr (fun i => ?_),?_⟩⟩
  · have l := (t (2*i.val+1) (by omega)).1
    cases a
    · exact l.1
    exact l.2.1
  intro i j ij
  rw [e i,e j]
  have x := ((B (2*i.val)).upper.trans_lt (h (2*i.val) (2*i.val+1) (by omega) (by omega))).le
  have y := (h (2*i.val+1) (2*j.val) (by omega) (by omega)).trans_le (B (2*j.val)).lower
  cases a
  · exact ⟨x,(B _).le.trans_lt y⟩
  exact ⟨x.trans (B _).le,y⟩

end
end Voronoi.LocalJumps
