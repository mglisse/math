import Voronoi.Copies.Spatial
import Voronoi.Copies.Collect
import Voronoi.Transverse.Plan

/-!
# Local tests on copies suffice in the spatial order
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

open Short Transverse

variable {S : Sample R3 χ} {j : Finset S.label} {X₀ : Finset S.label → R3}
variable {g₀ : Finset S.label → Finset S.label} {K R : ℝ} {cost : ℕ → ℕ}
variable {π₀ : β → S.label} {name : S.label → S.label → β}

/-- The assignment of copies is fixed before a new spatial origin
and a subfamily of witnesses are selected. -/
def Trial (S : Sample R3 χ) (π₀ : β → S.label) (name : S.label → S.label → β)
    (n : ℕ) (R : ℝ) (cost : ℕ → ℕ) :=
  ∀ O U, ∀ h : U ⊆ S.M, Positioned ((S.inUnits O one_pos).within U h) →
    ∀ A : Series ((S.inUnits O one_pos).within U h) S.d n R,
      Price π₀ name A.record (cost (levels S.n))

theorem Trial.sub (t : Trial S π₀ name n R cost) {U} (m : U ⊆ S.M) :
    Trial (S.within U m) π₀ name n R cost :=
  fun O _ h => t O _ (h.trans m)

theorem Trial.price (t : Trial S π₀ name n R cost) (V : Motion χ)
    (gap : 4000*max 1 R < K) (many : 2*(V.need+n) < b)
    (a : Places S id S.d X₀ g₀) (hj : j ∈ S.M) (A : Annuli b K) :
    Price π₀ name (A.record (occurrences S.M) (reprPt id S.d X₀ g₀) j)
      ((density (V.price V.need (levels S.n)) + cost (levels S.n)) * (2*2^b)) := by
  have len : Fintype.card Bool * (V.need+n) < b := by simpa using many
  rw [show 2^b = Fintype.card Bool ^ b by simp]
  refine Price.steps (observe S id S.d X₀ g₀ j A) len ?_ ?_
  · intro x y g t
    obtain ⟨i,u,v⟩ := g.2 t
    exact ⟨_,i,Sample.hit u,v,rfl⟩
  intro tag r
  by_cases used : ∃ x y, A.record (occurrences S.M) (reprPt id S.d X₀ g₀) j x y ∧
      ∀ t, observe S id S.d X₀ g₀ j A tag (r t) x y
  case neg => exact Price.empty fun x y h => used ⟨x,y,h⟩
  rcases a.classify (q:=levels S.n) hj gap V A tag r used (fun _ _ h => h.1) (fun _ _ h => h.2)
    with s|⟨i,m,x,l,U,sub,fit,C,e⟩
  · exact (Price.sparse s S.rank_size).grow (Nat.le_add_right _ _)
  have pos : Positioned ((S.inUnits (S.Q i x) one_pos).within U sub) := by
    intro k hk y hy
    change ‖(S.inUnits (S.Q i x) one_pos).Q k y‖ ≤ 201*(S.d k/1)
    rw [Sample.shift,div_one]
    exact fit k hk y hy
  exact ((t _ _ sub pos C).mono e).grow (Nat.le_add_left _ _)

end
end Voronoi.Copies
