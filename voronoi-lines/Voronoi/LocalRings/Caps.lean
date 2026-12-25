import Voronoi.LocalRings.Geometry

/-!
# Taking the maximum over two incident stars
-/

namespace Voronoi.LocalRings

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space LocalGrid Exponent.Count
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

variable {Z β : Type} [Fintype Z] {V : Bool → Z → β} {e : Z → Name α ι}
variable {G₀ : ℝ} {Y : Z → ℕ → ℕ} {u v : Z}

def Earlier (V : Bool → Z → β) (Y : Z → ℕ → ℕ) (n : ℕ) :=
  ∀ a z w, V a z = V a w → ∀ i j, i < j → j < n → Y z i < Y w j

def patch (V : Bool → Z → β) (z : Z) := univ.filter fun w => ∃ a, V a w = V a z

def cap (V : Bool → Z → β) (Y : Z → ℕ → ℕ) (z : Z) (i : ℕ) :=
  (patch V z).sup fun w => Y w i

theorem upper (c : V a u = V a v) (Y : Z → ℕ → ℕ) (i : ℕ) : Y u i ≤ cap V Y v i :=
  Finset.le_sup (f:=fun w => Y w i) (mem_filter.mpr ⟨mem_univ _,a,c⟩)

theorem gap (o : Earlier V Y n) (z : Z) (l : s < t) (m : t < n) :
    cap V Y z s < Y z t := by
  have ne : (patch V z).Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,false,rfl⟩⟩
  obtain ⟨w,h,e⟩ := exists_mem_eq_sup _ ne (fun w => Y w s)
  obtain ⟨a,c⟩ := (mem_filter.mp h).2
  exact e.trans_lt (o a w z c s t l m)

omit [Fintype Z] in
theorem grow (o : Earlier V Y n) (z : Z) (l : s ≤ t) (m : t < n) :
    Y z s ≤ Y z t := by
  rcases l.eq_or_lt with rfl|u
  · exact le_rfl
  exact (o false z z rfl s t u m).le

theorem across (o : Earlier V Y n) (c : V a u = V a v) (l : s ≤ t) (m : t < n) :
    Y u s ≤ cap V Y v t :=
  (grow o u l m).trans (upper c Y t)

end
end Voronoi.LocalRings
