import Voronoi.Log.FixedFar
import Voronoi.Log.Blocks

/-!
# Five edges on a short arc with close contacts and a prescribed coordinate
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ} {D : ℕ}
variable {s : Scale E} {O T P U Q R B : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : TestGraph S q → Prop}
variable {W : E} {v c : ℝ}

namespace Tight

theorem arc (φ : Site E → Site E) (budget : CloseUniform K γ ξ σ n a)
    (wins : ArcWins s O U W (Sum.elim (φ ∘ G.A) (φ ∘ G.B)) univ G.links n σ a)
    (lo : 1/K ≤ v) (hi : v ≤ K) (line : U = v • T) (size : ‖W‖ ≤ K)
    (dir : Transverse f T u b) (unit : ‖T‖ = 1)
    (margin : 1/K ≤ u) (axis : γ ≤ ‖s.P f.e‖)
    (bound : ∀ i ∈ (Finset.univ : Finset (G.I ⊕ G.J)), ‖s.v (Sum.elim (φ ∘ G.A) (φ ∘ G.B) i)‖ ≤ K)
    (aligned : ∀ i ∈ (Finset.univ : Finset (G.I ⊕ G.J)), Aligned f.N (s.A (Sum.elim (φ ∘ G.A) (φ ∘ G.B) i) O) K ξ)
    (skew : ∀ i ∈ (Finset.univ : Finset (G.I ⊕ G.J)), ∀ j ∈ Finset.univ, i ≠ j →
      (Sum.elim (φ ∘ G.A) (φ ∘ G.B) i).foot (s.physical O) ≠ (Sum.elim (φ ∘ G.A) (φ ∘ G.B) j).foot (s.physical O))
    (angles : ∀ i ∈ (Finset.univ : Finset (G.I ⊕ G.J)), ∀ j ∈ Finset.univ, i ≠ j →
      -1 < inner ℝ (Sum.elim (φ ∘ G.A) (φ ∘ G.B) i).u (Sum.elim (φ ∘ G.A) (φ ∘ G.B) j).u ∧ inner ℝ (Sum.elim (φ ∘ G.A) (φ ∘ G.B) i).u (Sum.elim (φ ∘ G.A) (φ ∘ G.B) j).u < 1)
    (cuts : CloseCuts s (Sum.elim (φ ∘ G.A) (φ ∘ G.B)) univ G.links D)
    (z : Display (Has G)) (Y : Finset (Fin n))
    (mid : ∀ i ∈ Y, z.Bracket (slope s f O T (a i.val*v) ∘ φ ∘ S.L)
      (slope s f O T (a i.val*v) ∘ φ ∘ S.L)) :
    Y.card ≤ defects q D := by
  by_contra! hY
  obtain ⟨δ,r,η,ε,b⟩ := budget
  obtain ⟨C,count,cut⟩ := cuts f O T n a v ξ
  have target := b.target.trans (mul_le_mul_of_nonneg_right margin b.list.px.le)
  have size' : 1 ≤ K*u := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans_le b.big)).mp margin
  let F := Sum.elim (φ ∘ G.A) (φ ∘ G.B)
  let Z := Y.image Fin.val
  have sub : Z ⊆ Finset.range n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  have many : C.card + (univ : Finset (G.I ⊕ G.J)).card^2 < Z.card := by
    unfold Z
    rw [card_image_of_injective _ Fin.val_injective,card_univ,Fintype.card_sum]
    exact ((Nat.add_le_add_right count _).trans (size_close G D)).trans_lt hY
  have center (i : ℕ) (_ : i ∈ Z) : 0 < a i*v ∧
      Icc (a i*v-a i*v/2) (a i*v+a i*v/2) ⊆ span a v i ∧
      2*(ξ+3*(1+K^2)*(a i*v)) ≤ 1/(4*K^2) := by
    obtain ⟨p,inc,z⟩ := b.list.center lo hi i
    refine ⟨p,inc,?_⟩
    linarith only [b.err,mul_le_mul_of_nonneg_left
      (show a i*v ≤ r by linarith only [p,z]) (show 0 ≤ 1+K^2 by positivity)]
  have trials : Trials s O dir F univ G.links K σ ξ η ε Z (span a v) C := by
    refine ⟨unit,size',b.width,b.tiny,b.small,b.axis.trans axis,b.acc,b.narrow,
      bound,aligned,skew,angles,?_,restrict (b.list.candidates (b.list.pc.trans_le lo)) sub,
      many,fun i hi => ⟨_,center _ hi⟩,
      fun i hi' => wins.trial b.list b.limit lo hi line size dir target (sub hi'),
      fun i hi' => cut i (sub hi')⟩
    intro i hi'
    obtain ⟨j,hj,g⟩ := G.active _ hi'
    obtain ⟨Y,dist,win⟩ := wins.innerWin _ hi' _ hj g
    refine ⟨Y-O,dist,?_⟩
    rw [add_sub_cancel]
    exact fun _ hk => win.left hk
  obtain ⟨i,hi,inj,na⟩ := select trials G.active (fun k => a k*v) center
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have eq : F = φ ∘ G.sites := by funext l; cases l <;> rfl
  change InjOn (slope s f O T (a j.val*v) ∘ F) _ at inj
  change NoAlternation G.links univ (slope s f O T (a j.val*v) ∘ F) at na
  rw [eq] at inj na
  exact z.close (slope s f O T (a j.val*v) ∘ φ) inj na (mid j hj)

end Tight

end Voronoi.Log
