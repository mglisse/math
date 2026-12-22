import Voronoi.Breadth.Steps

/-!
# Applying the angular graph test after selecting the common axis
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ}

open Polar Steps

theorem Steps.graph (P : Angles χ) (q : ℕ)
    (g : WideGap c (P.atQ 0).K K) (high : 100*c ≤ (P.atQ 0).δ)
    (pack : Spatial.Packing ℝ K D₀)
    (d₀ : Steps S c ε η J s w F (n*2+1)) (size : amount D₀ (P.atQ 0).b ≤ n) :
    Sparse univ F q (P.labels (levels S.n)) := by
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty (fun x y f => ne ⟨x,y,f⟩)
  obtain ⟨x,y,a⟩ := ne
  let e₀ : Edges S F := ⟨(x,y),a⟩
  let p := P.atQ q
  obtain ⟨o,_,d,_,_,⟨b,_,h⟩,out⟩ :=
    (d₀.down e₀).select (k:=p.b) (by linarith only [g.two] : 0 < K) pack
      (by rw [card_univ,Fintype.card_fin]; exact size)
  choose r _ t using out
  let N := d₀.axis b e₀
  let row : Rows S F p.b := fun i => d₀.row (pair (r i) 0)
  let z := fun i => univ.image (row i)
  have f (i) (e : Edges S F) : Witness S N p.δ (row i e) e.val.1 e.val.2 ∧
      d.lo i ≤ 20*β S N (row i e) ∧ c*β S N (row i e) ≤ 8*d.hi i :=
    d₀.witness g high e₀ h d.core_pos (d.near i) (t i) e
  have large : 160*p.K ≤ c*K := g.gap
  refine p.chain (k:=1) (R:=p.K) (dir:=true) (P.bound q S) (d₀.unit b e₀)
    (by linarith only [p.large]) (by decide) (by simp) (by simp) z ?_ ?_ ?_
  · intro i j adj l hl u hu
    obtain ⟨e,_,rfl⟩ := mem_image.mp hl
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    have gap := d.gaps (show i < j from Fin.lt_def.mpr (by omega))
    change p.K*β S N (row i e) ≤ β S N (row j v)
    have pc := d₀.setup.pos
    apply le_of_mul_le_mul_left _ pc
    linarith only [mul_le_mul_of_nonneg_left (f i e).2.2 (by linarith only [p.large] : 0 ≤ p.K),
      mul_le_mul_of_nonneg_right large ((d.lo_pos i).trans_le (d.valid i)).le,
      mul_le_mul_of_nonneg_left (gap.trans (f j v).2.1) pc.le]
  · intro i l hl
    obtain ⟨e,_,rfl⟩ := mem_image.mp hl
    exact (f i e).1.pos
  intro x y g i
  let e : Edges S F := ⟨(x,y),g⟩
  exact ⟨row i e,mem_image_of_mem _ (mem_univ _),(f i e).1⟩

end
end Voronoi.Breadth
