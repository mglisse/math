import Voronoi.Bearings.Turns

/-!
# Discarding at most one angular interval at each endpoint
-/

namespace Voronoi.Bearings

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

open Azimuth
variable {C₁ : Departure.Gauge} {A₁ : Departure.Net C₁}
variable {Z₁ : S.label → R3} {μ ν : ℝ} {a₁ b₁ : Fin n → ℝ}

def Clear (c α β : ℝ) : Prop := 2*c ≤ α ∨ 4*β ≤ c

def column (n : ℕ) (j : Fin 3) : Fin n ↪o Fin (3*n) :=
  OrderEmbedding.ofStrictMono (fun u => ⟨3*u.val+j.val,by omega⟩) (by
    intro u v l
    change 3*u.val+j.val < 3*v.val+j.val
    omega)

theorem one (I : Axial.Intervals p a₁ b₁) (c : ℝ) {u v : Fin n} (lt : u < v)
    (low : ¬ Clear c (a₁ u) (b₁ u)) (high : ¬ Clear c (a₁ v) (b₁ v)) : False := by
  have a := (I.pos u).trans_le (I.valid u)
  have d : 8 ≤ p.K := by linarith only [p.gap,p.length]
  linarith only [lt_of_not_ge (fun e => low (.inr e)),lt_of_not_ge (fun e => high (.inl e)),
    I.gap lt,mul_le_mul_of_nonneg_right d a.le]

variable {l z₀ : Fin (3*n) → ℝ}

def clearColumn (l z₀ : Fin (3*n) → ℝ) (c : ℝ) (j : Fin 3) :=
  ∀ u, Clear c (l (column n j u)) (z₀ (column n j u))

theorem chooseColumn (I : Axial.Intervals p l z₀) (c d : ℝ) :
    ∃ j, clearColumn l z₀ c j ∧ clearColumn l z₀ d j := by
  let bad (x : ℝ) := univ.filter (fun j => ¬clearColumn l z₀ x j)
  have small (x) : (bad x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨u,h⟩ := not_forall.mp (mem_filter.mp hi).2
    obtain ⟨v,g⟩ := not_forall.mp (mem_filter.mp hj).2
    have e : column n i u = column n j v := le_antisymm
      (le_of_not_gt fun t => one I x t g h) (le_of_not_gt fun t => one I x t h g)
    have r : 3*u.val+i.val = 3*v.val+j.val := congrArg Fin.val e
    omega
  by_contra! h
  have sub : univ ⊆ bad c ∪ bad d := by
    intro j _
    by_cases g : clearColumn l z₀ c j
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h j g⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g⟩)
  have e := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (small c) (small d)))
  simp at e

end
end Voronoi.Bearings
