import Voronoi.Rings.Places

/-!
# Reduction to the angular tests outside the diameter case
-/

namespace Voronoi.Rings

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}

def Target (p : Plot.Parameters χ) (h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {κ₁ : Type} {tag : Finset S.label → κ₁} {O : R3},
    levels S.n = h → Scene f → Needle.Prices S f.t f.R n →
    ∀ I, Peak.Kind f I tag → Place f I O →
      Sight.Select I 16 (Sight.Tests f.R tag (Guard.band S) h n)

theorem sufficient (V : Motion χ) (pv : ∀ b, Agreement.Bound depth₀ (V.price b))
    (y : Needle.Uniform (Target p) (Agreement.Bound depth₀)) :
    Needle.Uniform (Peak.Target p) (Agreement.Bound depth₀) := by
  obtain ⟨d,a,v⟩ := ((y.and (paid V pv)).and (Needle.Uniform.fixed (Agreement.Bound depth₀) 32))
  refine ⟨d,a,?_⟩
  rintro h n l S f κ k eq s z I u b ⟨O,c|⟨t,c⟩⟩ <;> obtain ⟨⟨r,q⟩,room⟩ := v h n l
  · let col i := decide (Close f O i ∧ Distant S O i)
    apply Sight.Select.mono (N:=16*2) _ room
    have d : Sight.Select I 2 (fun J => (∀ i ∈ J, Close f O i ∧ Distant S O i) ∨
        ∀ i ∈ J, Within f O i) := by
      apply Sight.select ((card_le_univ (I.image col)).trans (by simp))
      rintro J j ⟨t,m⟩ g
      by_cases w : Close f O t ∧ Distant S O t
      · left
        intro i y
        simpa [col,w] using g i y t m
      right
      intro i y
      have hb : col t = false := decide_eq_false w
      exact ⟨c _ (j y),of_decide_eq_false ((g i y t m).trans hb)⟩
    apply d.next
    rintro J j _ (w|w)
    · exact (stage q eq z (j.trans u) w).map fun _ _ _ a => .inl a
    exact r eq s z J (b.sub j) (O:=O) ⟨j.trans u,.inl w⟩
  exact (r eq s z I b (O:=O) ⟨u,.inr ⟨t,c⟩⟩).mono (by omega)

theorem result (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : Needle.Uniform (Target p) (Agreement.Bound depth₀)) : Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  Peak.result V pv pz (sufficient V pv y)

end
end Voronoi.Rings
