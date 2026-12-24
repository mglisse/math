import Voronoi.Descent.Contacts

/-!
# A graph test when all the steps have pins
-/

namespace Voronoi.Descent

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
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

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

abbrev reserve (n : ℕ) := Fintype.card Bool*(n+1)
def fee (n : ℕ) (f : ℕ → ℕ) (l : ℕ) := Fintype.card Bool^(reserve n+1)*f l

theorem slow (n : ℕ) (h : Slow f) : Slow (fee n f) := (Slow.const _).mul h

namespace Plan
variable (p : Plan S c ε η J K U w sign)
include p

theorem pinned (q : ℕ) (test : Direct (χ:=χ) (n+1) f)
    (A : Fin (reserve n+1) → Finset (Finset S.label))
    (growth : ∀ ⦃r r'⦄, r < r' → ∀ i ∈ A r, ∀ j ∈ A r', 4*w i ≤ w j)
    (full : ∀ x y, F x y → ∀ r, ∃ i ∈ A r, ∃ z, Pin S ε s (w i) i x y z) :
    Sparse univ F q (fee n f (levels S.n)) := by
  let flag := fun (l : Bool) t x y => ∃ i ∈ A t, Pin S ε s (w i) i x y (if l then x else y)
  refine Sparse.steps flag (Nat.lt_succ_self (reserve n)) ?_ ?_
  · intro x y g r
    obtain ⟨i,u,z,h⟩ := full _ _ g r
    rcases h.first with rfl|rfl
    · exact ⟨true,i,u,h⟩
    exact ⟨false,i,u,h⟩
  intro l o
  let H := fun r : Fin (n+1) => (A (o r.castSucc)).filter fun i =>
    i ∈ S.M ∧ s ≤ ε*w i ∧ ∀ z ∈ i, ‖S.Q i z‖ ≤ 2*s
  refine test q S U _ ⟨p.cap,H,sign,?_,?_⟩
  · intro r r' lt i mi j mj x a b
    obtain ⟨ai,u,h,t⟩ := mem_filter.mp mi
    obtain ⟨aj,v,_,t'⟩ := mem_filter.mp mj
    have d := growth (o.strictMono (Fin.castSucc_lt_castSucc_iff.mpr lt)) _ ai _ aj
    refine p.move u v (p.ordered u v d a b (t _ a) (t' _ b) h) a b (p.near h ?_ u)
    rw [dist_eq_norm]
    linarith only [t _ a,t' _ b,norm_sub_le (S.Q i x) (S.Q j x)]
  intro x y g r
  obtain ⟨i,u,a⟩ := g.2 r.castSucc
  obtain ⟨j,v,b⟩ := g.2 (Fin.last (n+1))
  have d := growth (o.strictMono (Fin.castSucc_lt_last r)) _ u _ v
  have t := p.tiny a.hit.mem b.hit.mem d a.mem b.mem a.near b.near a.small
  exact ⟨i,mem_filter.mpr ⟨u,a.hit.mem,a.small,t⟩,a.hit⟩

end Plan

end
end Voronoi.Descent
