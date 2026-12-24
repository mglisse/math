import Voronoi.Slide.Band

/-!
# The moving pairs test for repeated long requests
-/

namespace Voronoi.Slide

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Sentry Horizon
variable {Z₀ : s.Cell}

def count (V : Motion χ) (D : ℕ) := Horizon.steps D V.need + 2

def pay (V : Motion χ) (h : ℕ) := density (V.price V.need h)

theorem graph (V : Motion χ) (o : Branches.Traversal w)
    (q : Spatial.Packing (R3 × ℝ) (64*10^30+2) D₁)
    (b : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.long e i = f.R.long e j →
      s.coarse i = s.coarse j → Beam.Pair f e i j) :
    Recurs I (w ∘ s.fine) (f.R.long e) s.coarse (count V D₁) (pay V (levels S.n)) := by
  intro E A mem edge cell ord
  rcases E.eq_empty_or_nonempty with z|u
  · exact Horizon.empty z _
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr u
  have v : Anchors.amount 0 D₁ (V.need+1) ≤ count V D₁ := Nat.le_add_right _ _
  obtain ⟨B,d,r,hr⟩ := Node.select o (a:=fun t u => s.fine (A t u)) ord
    (by norm_num : (0:ℝ) < 10^30) q v
  apply Horizon.pay
  refine Copies.Price.sparse (V.cover (S:=S.inUnits B.center one_pos) (F:=edges E) (levels S.n)
    (a:=fun i => d.lo i.succ/100) (z:=fun i => 100*d.hi i.succ)
    le_rfl (fun i => (div_pos (d.lo_pos _) (by norm_num)).le) ?_ ?_ ?_) S.rank_size
  · intro i
    linarith only [d.lo_pos i.succ,d.valid i.succ]
  · intro i j l
    linarith only [d.gaps (Fin.succ_lt_succ_iff.mpr l),d.hi_pos i.succ]
  intro x y g i
  let a : ↥E := ⟨(x,y),g⟩
  have w := b (mem (r 0) a) (mem (r i.succ) a)
    ((edge _ a).trans (edge _ a).symm) (cell _ _ a)
  have ex (t) : f.R.atEnd e (A t a) = x := congrArg Prod.fst (edge t a)
  have ey (t) : f.R.z (A t a) = y := congrArg Prod.snd (edge t a)
  have h := f.roles.long w.later e
  rw [ex,ey] at h
  refine ⟨_,⟨h.mem,h.left,h.right,h.ne⟩,?_⟩
  intro z y₀
  rw [←ex (r 0),←ey (r 0)] at y₀
  rw [Bundle.translated_foot,←dist_eq_norm]
  exact band w y₀ (d.lo_pos 0) (hr 0 a) (hr i.succ a) (d.gaps (Fin.succ_pos i))

end
end Voronoi.Slide
