import Voronoi.Windows.Rows

/-!
# Counting both first appearances and all later observations
-/

namespace Voronoi.Windows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
open Plateaus (Again bands)
variable {u₀ : Finset S.label → ℝ}
def Split (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h w, Twin P S c ε η J (unitCost η (levels S.n)) a t h w ∧
    ∀ i ∈ S.M, ∀ j ∈ S.M, w i < w j → Dyadic.idx (S.d i) < Dyadic.idx (S.d j)

def Colored (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h w, Twin P S c ε η J (unitCost η (levels S.n)) a t h w

theorem colored (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Colored P c ε η J) := by
  have early := Plateaus.sorted V P p g
  have late : Guard.Bound (χ:=χ) (Split P c ε η J) := by
    refine (ready V P p g).split early ?_
    rintro S ⟨a,t,h,w,d,q⟩
    let z := fun i => decide (Again S w i)
    refine ⟨z,?_⟩
    intro i _
    have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    by_cases e : z i = true
    · exact .inl ⟨a,t,w,d.late q sub (fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e)),
        (d.sub sub).sized⟩
    exact .inr ⟨a,t,h,d.first sub (fun _ m f => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true f)))⟩
  refine late.split early ?_
  rintro S ⟨a,t,h,w,d⟩
  let z := fun i => decide (Again S w i)
  refine ⟨z,?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases e : z i = true
  · exact .inl ⟨a,t,h,w,d.sub sub,fun _ m _ l => d.order (sub m) (sub l)
      (of_decide_eq_true ((mem_fiber.mp l).2.trans e))⟩
  exact .inr ⟨a,t,h,d.first sub (fun _ m f => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true f)))⟩

end
end Voronoi.Windows
