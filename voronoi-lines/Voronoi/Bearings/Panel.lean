import Voronoi.Bearings.Observe

/-!
# Counting pairs by the three retained lists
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

def fee (A₁ : Departure.Net C₁) (h : ℕ) :=
  3*(16*(4*(A₁.coeff*(Nat.log 2 h+2))))

theorem fee_slow (A₁ : Departure.Net C₁) : Slow (fee A₁) :=
  (Slow.const 3).mul ((Slow.const 16).mul ((Slow.const 4).mul
    ((Slow.const A₁.coeff).mul (Slow.log.add (.const 2)))))

theorem panel (A₁ : Departure.Net C₁) (tiny : p.ε ≤ C₁.ε/2) (large : C₁.K ≤ p.K)
    {l z₀ : Fin (3*A₁.steps) → ℝ} (unit : ‖N‖ = 1) (c : Aligned S B (p.ε/16))
    (I : Axial.Intervals p l z₀)
    (choose : ∀ ⦃x y⦄, F x y → ∀ u, Pick S p N s T B (l u) (z₀ u) x y) :
    Sparse univ F q (fee A₁ (levels S.n)) := by
  choose Z c₀ center using c.center N s
  let G (j : Fin 3) (x y : S.label) := F x y ∧
    clearColumn l z₀ (c₀ x) j ∧ clearColumn l z₀ (c₀ y) j
  refine Sparse.finite G (Fintype.card_fin _).le ?_ ?_
  · intro x y g
    obtain ⟨j,w⟩ := chooseColumn I (c₀ x) (c₀ y)
    exact ⟨j,g,w⟩
  intro j
  let t := column A₁.steps j
  have u := I.sub t
  refine Sample.by_roles (S:=S) (F:=G j)
    (fun _ _ h => (choose h.1 (t ⟨0,Nat.succ_pos _⟩)).roles) ?_
  intro r v n
  let V := univ.filter (fun z => S.color z = r ∨ S.color z = v)
  have size : V.card ≤ S.n := card_le_univ _
  have dist : Arbitrary.Distinct S.L :=
    fun i j ne _ _ => abs_lt.mpr (S.skew.angle i j ne)
  refine Sparse.grow (A₁.sparse (left:=fun z => S.color z = r) (Z:=Z) unit
    u.pos u.valid ?_ dist size ?_ ?_ ?_) (Nat.mul_le_mul_left _ (A₁.price _))
  · intro k o lt
    exact (mul_le_mul_of_nonneg_right large ((u.pos k).trans_le (u.valid k)).le).trans (u.gap lt)
  · rintro x y ⟨e,g,h⟩
    exact ⟨mem_filter.mpr ⟨mem_univ _,.inl e⟩,mem_filter.mpr ⟨mem_univ _,.inr g⟩⟩
  · rintro x y ⟨e,g,_⟩
    exact ⟨e,fun b => n (b.symm.trans g)⟩
  rintro x y ⟨e,g,h,a,b⟩ k
  exact observe (choose h (t k)) unit tiny V (fun _ m => by rw [e,g]; exact (mem_filter.mp m).2)
    (fun z _ => center z) (fun _ _ => ⟨trivial,trivial⟩) (a k) (b k)

end
end Voronoi.Bearings
