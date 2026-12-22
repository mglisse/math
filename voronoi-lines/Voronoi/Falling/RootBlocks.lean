import Voronoi.Falling.RootSteps

/-!
# Counting the roots across groups
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Root
variable (b : Root S c ε η J a t h w)
include b

theorem blocks (V : Motion χ) (q : ℕ) (d : Scales.Run (χ:=χ) c ε η J (total n l₀) m f)
    (ax : Plateaus.Axes (χ:=χ) c ε J n) (col : Coloring (χ:=χ) ε l₀)
    (g : Spacing 2 ε M) (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (steps V (rootSteps m)) M) :
    Sparse univ A.record q (price V (rootFee m f) (levels S.n)) := by
  obtain ⟨l,a,o⟩ := b.make ax col
  have t := Scales.fine b.setup
  refine breakup V q t.pe (t.ec.trans t.cap) g.big g.jump (fun _ m => b.size_pos m) size
    (Pinned S w ε) ?_ ?_ A
  · intro s i x y z k hit hz h small earlier low
    have r := b.size_pos earlier.mem
    refine ⟨hit,hz,by linarith only [h,low,r],?_,small⟩
    intro u v
    exact ((S.L u).sizes (S.X k)).1.trans
      (by change ‖S.Q k u‖ ≤ s; linarith only [size _ earlier.mem _ (earlier.mem_of v),low,r])
  intro s U F sub gap cover
  let step := fun (k : Bool) r x y => ∃ i ∈ U r, Pinned S w ε s i x y (if k then y else x)
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card Bool * spanSteps m)) ?_ ?_
  · intro x y g v
    obtain ⟨i,u,z,e⟩ := cover _ _ g v
    rcases e.first with rfl|rfl
    · exact ⟨false,i,u,e⟩
    exact ⟨true,i,u,e⟩
  intro k r
  refine o.one (s:=s) d (U ∘ r) (fun v => sub _) ?_ (fun x y => if k then y else x)
    (fun _ _ h => h.2)
  intro i j lt x hx y hy
  exact (mul_le_mul_of_nonneg_right g.high (b.size_pos (sub _ hx)).le).trans
    (gap (r.strictMono lt) x hx y hy).le

end Root

end
end Voronoi.Falling
