import Voronoi.Powers.Choice

/-!
# Keeping the choice for one pair fixed across repetitions
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs

def bright (S : Sample R3 χ) (b : Finset S.label → ℕ) (i : Finset S.label) (x y : S.label) :=
  2*length S i x y < ceiling (b i)*width S i x y

structure Allowed (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ) : Prop where
  wide : ∀ ⦃i x y⦄, S.Hit i x y → S.d i ≤ ceiling (b i+m)*width S i x y
  thin : ∀ i ∈ S.M, ∀ T ⊆ i, 3 ≤ T.card → ∀ x ∈ T, ∀ y ∈ T,
    ∃ u ∈ T, ∃ v ∈ T, ceiling (b i)*‖side S i x y‖ ≤ 2*length S i u v
  angle : ∀ ⦃i x y⦄, S.Hit i x y → bright S b i x y →
    1 ≤ ceiling (b i+m)*Bundle.gap (S.L x).u (S.L y).u

def mode (S : Sample R3 χ) (b : Finset S.label → ℕ) (i : Finset S.label) :=
  fun e : Fin (S.k+2) × Fin (S.k+2) => decide
    (∃ x ∈ i, ∃ y ∈ i, S.color x = e.1 ∧ S.color y = e.2 ∧ bright S b i x y)

theorem agree (f : S.Hit i x y) (g : S.Hit j x y)
    (b : bright S b₀' j x y) (p : mode S b₀' i = mode S b₀' j) : bright S b₀' i x y := by
  let e := (S.color x,S.color y)
  have w : mode S b₀' i e = true := by
    rw [p]
    exact decide_eq_true ⟨x,g.left,y,g.right,rfl,rfl,b⟩
  unfold mode at w
  obtain ⟨u,l,v,r,a,c,h⟩ := of_decide_eq_true w
  have a₀ : u = x := S.s.inj i f.mem l f.left a
  have c₀ : v = y := S.s.inj i f.mem r f.right c
  rwa [a₀,c₀] at h

def Mixed (m : ℕ) (S : Sample R3 χ) := ∃ b, Allowed S m b

theorem parts (h : Mixed m S) :
    ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ 2^(4*4) ∧ ∀ i ∈ S.M, Law m (S.piece z i) := by
  obtain ⟨b,t⟩ := h
  let z := mode S b
  refine ⟨_,z,(card_le_univ _).trans ?_,?_⟩
  · simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have d : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul d d)
  intro k _
  have sub : (S.piece z k).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨b,fun _ _ _ l => t.wide ⟨sub l.mem,l.left,l.right,l.ne⟩,
    fun i mi => t.thin i (sub mi),?_⟩
  intro i j x y f g
  by_cases a : bright S b j x y
  · have l : S.Hit i x y := ⟨sub f.mem,f.left,f.right,f.ne⟩
    exact .inr (t.angle l (agree l ⟨sub g.mem,g.left,g.right,g.ne⟩ a
      ((mem_fiber.mp f.mem).2.trans (mem_fiber.mp g.mem).2.symm)))
  exact .inl (le_of_not_gt a)

end
end Voronoi.Powers
