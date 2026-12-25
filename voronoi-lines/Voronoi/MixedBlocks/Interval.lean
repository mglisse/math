import Voronoi.TallBlocks.Frame
import Voronoi.Log.Parabolic

/-!
# A common order on a parabolic interval
-/

namespace Voronoi.MixedBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Local Height Mixed Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m q n b D : ℕ} {S : Sample E} {G : TestGraph S q}
variable {u : Units E} {N v e₁ e₂ : E} {c K J H P ξ μ σ C η R : ℝ}
variable {x y : S.label} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}

theorem interval (d : Mixed.Precision c K J μ σ ξ n a) (seed : Frame E)
    (ph : 0 < H) (scale : u.A = u.B^2/H) (cap : H/u.B ≤ ξ) (shift : |u.base|/u.B ≤ ξ)
    (flat : z u.s.N v = 0) (unit : ‖v‖ = 1)
    (left : Mixed.Family u.s.N G.A e₁ u.base H K ξ (Icc u.B (2*u.B)))
    (right : Mixed.Family u.s.N G.B e₂ u.base H K ξ (Icc u.B (2*u.B)))
    (pin : Has G x y)
    (gap : c ≤ offset u.s.N H u.base (S.L x)-offset u.s.N H u.base (S.L y))
    (hits : ∀ t ∈ Icc u.B (2*u.B), ∀ e ∈ G.edges,
      Mixed.Hit G.A G.B (G.l e) (G.m e) u.s.N v t H c K ξ)
    (cuts : CutBound u.s (u.site ∘ G.A) (u.site ∘ G.B) G.edges G.l G.m D)
    (many : Log.defects q D < n) : SixEdges.Blocks G := by
  have hb : u.B ∈ Icc u.B (2*u.B) := ⟨le_rfl,by linarith only [u.pb]⟩
  have pc := d.margins.positive
  let p := offset u.s.N H u.base (S.L x)
  let r := offset u.s.N H u.base (S.L y)
  let g := ((inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2)/(2*(p-r))
  have den : 0 < 2*(p-r) := mul_pos (by norm_num) (pc.trans_le gap)
  have eq : 2*(p-r)*g = (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2 := mul_div_cancel₀ _ den.ne'
  have data :
      Mixed.Role u G.A e₁ p H K ξ (2*scoreErr K ξ/c) ∧
      Mixed.Role u G.B e₂ r H K ξ (2*scoreErr K ξ/c) ∧
      ∀ t ∈ Icc u.B (2*u.B), ∀ e ∈ G.edges,
        WindowWin G.A G.B (G.l e) (G.m e) u.s.N v t H g ξ (heightErr c K (scoreErr K ξ)) ∧
        c ≤ g ∧ |g| ≤ K ∧ c^2 ≤ (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2 := by
    obtain ⟨z,ex,ey⟩ := pin
    obtain ⟨lSeen,rSeen⟩ := present d unit G.usedLeft G.usedRight (hits u.B hb)
    have lf := (left).role pc lSeen (G.l z)
    have rt := (right).role pc rSeen (G.m z)
    have e : G.A (G.l z) = S.L x := congrArg S.L ex
    have e' : G.B (G.m z) = S.L y := congrArg S.L ey
    rw [e] at lf
    rw [e'] at rt
    exact ⟨lf,rt,fun t ht y hy => (hits t ht y hy).near d unit gap eq lf rt
      ((left).param _ ht _) ((right).param _ ht _)⟩
  obtain ⟨z,hz⟩ := G.exists_edge
  obtain ⟨l,r',all⟩ := data
  obtain ⟨_,lo,hi,sep⟩ := all _ hb _ hz
  have atBase : Setting u v g H c K ξ := ⟨ph,scale,cap,shift,flat,unit,lo,hi⟩
  have low := sep.trans (chord_lower unit flat e₁ e₂ p r)
  have pm := (sq_pos_of_pos pc).trans_le low
  have up := chord_upper u.s.unit l.unit r'.unit unit l.size r'.size
  obtain ⟨perp,lm,rm⟩ := margins u.s.unit unit l.unit r'.unit flat l.hor r'.hor eq sep
  obtain ⟨lb,ub,size⟩ := d.margins.arc u.s.unit unit flat hi
  refine TallBlocks.distant (G:=G) u.site d.budget seed (s:=u.s) (O:=Mixed.base u v g)
    (P:=residual u.s.N v e₁ g) (T:=residual u.s.N v e₂ g)
    (d.margins.chord.trans low) perp lb ub size many ?_
  obtain ⟨_,_,_,_,_,_,b⟩ := d.budget
  exact ⟨interval_to_arc scale G.usedLeft G.usedRight (fun t ht y hy => (all t ht y hy).1)
      d.curve b.list.pos b.list.unit,
    l.base_data atBase d.margins d.small d.tiny d.base pm up lm,
    r'.base_data atBase d.margins d.small d.tiny d.base pm up rm,cuts⟩

end
end Voronoi.MixedBlocks
