import Voronoi.FixedWidth.Plan
import Voronoi.Paths.Combined

/-!
# Counting both classes of retained marks
-/

namespace Voronoi.FixedWidth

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

def Split (c ε η J : ℝ) (m : ℕ) (S : Sample R3 χ) :=
  ∃ z : Finset S.label → Bool, ∀ i ∈ S.M, Planned 2 c ε η J m (S.piece z i)

theorem Report.split (p : Report S c ε η J H δ a t I root n) (g : Tagging (χ:=χ) c ε J m) :
    Split c ε η J m (S.within I p.sub) := by
  let z := fun i => decide (i = root i)
  refine ⟨z,?_⟩
  intro i _
  let U := ((S.within I p.sub).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  refine p.plan g U sub ?_
  intro j hj k hk
  have e : z j = z k := (mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm
  exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩

def Ready (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ H a t, Data S c ε η J H (unitCost η (levels S.n)) a t

theorem ready (V : Motion χ) (P : Angles χ) (h : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (Ready c ε η J) := by
  obtain ⟨m,make⟩ := tagging (χ:=χ) h
  have both : Guard.Bound (χ:=χ) (Split c ε η J m) := by
    refine (planned V P h g 2 m).partition 2 ?_
    rintro S ⟨z,d⟩
    exact ⟨Bool,z,(card_le_univ _).trans (by decide),d⟩
  obtain ⟨f,s,w⟩ := both
  refine ⟨_,(Repetition.Small.const 2).mul s,?_⟩
  rintro S ⟨H,a,t,p⟩
  let δ := unitCost η (levels S.n)
  obtain ⟨I,root,b,x⟩ := assign S 2 η (travel H δ ∘ S.d) h.ph
  have r : Report S c ε η J H δ a t I root (levels S.n) := ⟨p,x⟩
  have v := w _ (r.split make)
  have e : I.card ≤ (Count.support S.M).card * f (levels S.n) :=
    v.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono x.sub)))
  exact b.trans ((Nat.mul_le_mul_left 2 e).trans_eq (by ring))

end
end Voronoi.FixedWidth
