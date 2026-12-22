import Voronoi.Plateaus.Cross

/-!
# One extra observation per block restores the actual diameter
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

namespace Cross
variable (p : Cross S c ε η J a t h w tag axis)
include p

theorem blocks (V : Motion χ) (q : ℕ) (d : Scales.Run (χ:=χ) c ε η J n m f) (g : Spacing 2 ε M)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (steps V (m+1)) M)
    (order : ∀ ⦃r v⦄, r < v → ∀ i ∈ A.part r, ∀ j ∈ A.part v, h i < h j) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  let I := S.M.filter fun j => ∀ k ∈ A.part 0, h k < h j
  have b : I ⊆ S.M := filter_subset _ _
  let T := S.within I b
  let Q := fun s i x y z => s ≤ ε/100000*w i ∧
    (s ≤ ε/100000*S.d i → Pinned T a T.d ε s i x y z)
  have e := Scales.fine p.setup
  refine breakupAlong V q e.pe (e.ec.trans e.cap) g.big g.jump (fun _ m => p.pos m) size A
    (fun i j => h i < h j) order Q ?_ ?_
  · intro s i x y z k hit hz near small early low k₀ after
    have r := p.pos early.mem
    have base (u) (m : u = x ∨ u = y) : ‖S.Q k u‖ ≤ s := by
      linarith only [size _ early.mem _ (early.mem_of m),low,r]
    have b₀ : i ∈ T.M := mem_filter.mpr ⟨hit.mem,after⟩
    refine ⟨small,fun l => ⟨⟨⟨b₀,hit.left,hit.right,hit.ne⟩,hz,?_,?_,l⟩,?_⟩⟩
    · change ‖S.Q i z‖ ≤ s
      linarith only [near,low,r]
    · intro u m
      exact ((S.L u).sizes (S.X k)).1.trans (base u m)
    intro u m j mj _
    have c := (mem_filter.mp (show j ∈ I from mj)).2 _ k₀
    refine ⟨S.Q k z,base _ hz,?_,?_⟩
    · change Height.h (S.L z).u ((S.L z).foot (S.X k)-(S.L z).foot (S.X i)) = _
      rw [map_sub,Bundle.offset,Bundle.offset,sub_self]
    change ‖(S.L u).residual (S.Q k z)‖ ≤ _
    rw [← Bundle.residual (S.L u) (S.X k)]
    exact p.across _ early.mem _ (b mj) c _ (early.mem_of m) _ (early.mem_of hz)
  intro s U F sub gap cover
  refine d q T t T.d tag axis s _ _ F ((p.sub b).rules s) (fun u => U u.succ) ?_ ?_
  · intro r v l
    exact gap (Fin.succ_lt_succ_iff.mpr l)
  intro x y xy r
  obtain ⟨k,l,_,small,_⟩ := cover _ _ xy 0
  obtain ⟨i,u,z,_,make⟩ := cover _ _ xy r.succ
  have g := p.big _ (sub _ l) _ (sub _ u) (gap (Fin.succ_pos r) _ l _ u)
  refine ⟨i,u,z,make (small.trans (mul_le_mul_of_nonneg_left ?_ e.pe.le))⟩
  linarith only [g,p.pos (sub _ l)]

end Cross

end
end Voronoi.Plateaus
