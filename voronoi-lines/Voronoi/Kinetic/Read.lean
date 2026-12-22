import Voronoi.Kinetic.Flip

/-!
# Reading many distinct flip times from the cubic word
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

variable {U : α → ℝ → Plane} {d₀ : ℝ}

theorem affine (M : α → Polynomial ℝ) (m : ℕ) (ε : ℝ) (i : Label m α) :
    ∃ a b : Plane, ∀ t, tracks m M ε i t = a + t • b := by
  cases i with
  | inl j => exact ⟨blue ε j.val,0,fun _ => by simp [tracks]⟩
  | inr i =>
    let P := M i
    refine ⟨point (1+ε*P.coeff 0) (ε*((P.coeff 1+P.coeff 3)/2)),
      point (-ε*P.coeff 3) (1+ε*((P.coeff 2+P.coeff 0)/2)),fun t => ?_⟩
    ext k
    fin_cases k <;> simp [tracks,red,Xr,Yr,dx,dy,P] <;> ring

variable {z : Fin (r+1) → ℝ} {w : Fin (r+1) → α}

theorem unique_span (inc : StrictMono z) {i k : Fin r} (a : t ∈ Span z i)
    (b : t ∈ Span z k) : i = k := by
  have f := inc.lt_iff_lt.mp (a.1.trans b.2)
  have g := inc.lt_iff_lt.mp (b.1.trans a.2)
  exact Fin.ext (le_antisymm (Nat.le_of_lt_succ f) (Nat.le_of_lt_succ g))

theorem System.draw [Fintype α] (H : System M z w m ε) (e : 0 < ε) (inc : StrictMono z)
    (card : Fintype.card α = n) :
    ∃ (a b : Fin (n+m+1) → Plane) (T : Finset ℝ),
      T.card = m*r ∧ ∀ t ∈ T, Flip (fun i s => a i + s • b i) t := by
  have h (u : Fin m × Fin r) := H u.1 u.2
  choose time span label E using h
  have inj : Function.Injective time := by
    intro x y g
    have d := E x
    have a := span x
    rw [g] at a d
    exact Prod.ext (d.row (E y) e) (unique_span inc a (span y))
  have N : Fintype.card (Label m α) = n+m+1 := by
    simp [Label,card]
    omega
  let f := Fintype.equivFinOfCardEq N
  choose a b ab using affine M m ε
  refine ⟨a ∘ f.symm,b ∘ f.symm,Finset.univ.image time,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    simp
  intro t ht
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
  have F := ((E u).flip e).relabel f
  have W : (fun i => tracks m M ε (f.symm i)) = (fun i s => (a ∘ f.symm) i + s • (b ∘ f.symm) i) :=
    funext fun i => funext (ab _)
  rw [W] at F
  exact F

end
end Voronoi.Kinetic
