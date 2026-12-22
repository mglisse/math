import Voronoi.Plateaus.Both
import Voronoi.Paths.Powers

/-!
# First occurrences and repeated width ranges
-/

namespace Voronoi.Plateaus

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

theorem bands (p : 0 < b) (e : 2*b ≤ B) : Dyadic.idx b < Dyadic.idx B := by
  by_contra! deny
  have g := Dyadic.upper B
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at g
  linarith only [e,g,Dyadic.lower p,
    zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) deny]

structure Ordered (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ) : Prop
    extends Group S c J a t where
  setup : Setup c ε η J
  choice : 128000000*c ≤ 1
  pd : 0 < δ
  low : δ ≤ η
  pos : ∀ i ∈ S.M, 0 < h i
  width : ∀ i ∈ S.M, h i ≤ a i*S.d i ∧ a i*S.d i ≤ 2*h i
  diameter : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (S.d i) < Dyadic.idx (S.d j) →
    2*S.d i ≤ S.d j ∧ h i ≤ h j ∧
    10000000000000000*J*S.d i ≤ η*(FixedWidth.fraction δ*S.d j) ∧
    10000000000000000*J*t i ≤ δ*t j
  jump : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j →
    10000000000000000*J*(a i*S.d i) ≤ δ*(a j*S.d j)

def Again (S : Sample R3 χ) (h : Finset S.label → ℝ) (i : Finset S.label) :=
  ∃ k ∈ S.M, Dyadic.idx (S.d k) < Dyadic.idx (S.d i) ∧ h k = h i

namespace Ordered
variable (p : Ordered S c ε η J δ a t h)
include p

theorem repeated (b : I ⊆ S.M) (all : ∀ i ∈ I, Again S h i) :
    Data (S.within I b) c ε η J δ a t h := by
  refine ⟨⟨p.toGroup.sub b,p.setup,p.choice,p.pd,p.low,fun _ m => p.pos _ (b m),?_,?_⟩,
    fun _ m => p.width _ (b m),fun _ mi _ mj e =>
      (p.diameter _ (b mi) _ (b mj) (bands (S.positive_d _ (b mi)) e)).2.2.2⟩
  · intro i mi j mj e
    exact (p.diameter _ (b mi) _ (b mj) (bands (S.positive_d _ (b mi)) e)).2.2.1
  intro i mi j mj lt
  obtain ⟨k,mk,small,eq⟩ := all _ mj
  have g : Dyadic.idx (S.d i) < Dyadic.idx (S.d j) := by
    by_contra! deny
    exact lt.not_ge (eq ▸ (p.diameter _ mk _ (b mi) (small.trans_le deny)).2.1)
  have f := mul_pos (p.pa _ (b mi)) (S.positive_d _ (b mi))
  refine ⟨(p.diameter _ (b mi) _ (b mj) g).1,?_⟩
  change 1000000*(a i*S.d i) ≤ δ*(a j*S.d j)
  linarith only [p.jump _ (b mi) _ (b mj) lt,
    mul_le_mul_of_nonneg_right p.setup.high f.le,f]

theorem first (b : I ⊆ S.M) (all : ∀ i ∈ I, ¬Again S h i) :
    Room (S.within I b) 2 c ε η J δ a t := by
  refine ⟨p.toGroup.sub b,⟨p.pd,?_,?_,?_⟩,p.setup,le_rfl,p.low,p.choice⟩
  · intro i mi j mj e
    have d := (p.diameter _ (b mi) _ (b mj) (bands (S.positive_d _ (b mi)) e)).2.2.1
    unfold FixedWidth.fraction at d
    change 10000000000000000*J*S.d i ≤ δ*S.d j
    have v := mul_pos p.pd (S.positive_d _ (b mj))
    linarith only [d,mul_le_mul_of_nonneg_right p.setup.hc v.le,v]
  · intro i mi j mj e
    have g := bands (S.positive_d _ (b mi)) e
    refine p.jump _ (b mi) _ (b mj) ((p.diameter _ (b mi) _ (b mj) g).2.1.lt_of_ne ?_)
    exact fun eq => all _ mj ⟨i,b mi,g,eq⟩
  intro i mi j mj e
  exact (p.diameter _ (b mi) _ (b mj) (bands (S.positive_d _ (b mi)) e)).2.2.2

end Ordered

def Sorted (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h, Ordered S c ε η J (unitCost η (levels S.n)) a t h

theorem sorted (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Sorted c ε η J) := by
  refine (ready V P p g).split (separated V P p g
    (show 2*c ≤ 1 by linarith only [p.tiny])) ?_
  rintro S ⟨a,t,h,d⟩
  let z := fun i => decide (Again S h i)
  refine ⟨z,?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases e : z i = true
  · exact .inl ⟨a,t,h,d.repeated sub (fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e))⟩
  exact .inr ⟨a,t,d.first sub (fun _ m f => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true f)))⟩

end
end Voronoi.Plateaus
