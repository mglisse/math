import Voronoi.SixEdges.Orders

/-!
# One common slice suffices for six edges
-/

namespace Voronoi.SixEdges

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {χ : Option ℕ} {S : Sample E χ} {q n m D : ℕ} {G : TestGraph S q}

open Local
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ}

theorem blocks (w : Annular s G O g.T δ A) (fine : A.Fits ξ r)
    (left : Reference s g f O G.A Q K r ξ ε d) (right : Reference s g h O G.B R K r ξ ε d)
    (b : Budget K μ σ m a r ξ δ η ε d)
    (cuts : AnnularCuts E q D) (many : D + (Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2) < n)
    (normal : Q-R = ‖Q-R‖ • g.N) (size : 1/K ≤ ‖Q-R‖) : Blocks G := by
  obtain ⟨C,c,sel⟩ := cuts.sep G s g O η
  obtain ⟨k,free,ra,rb⟩ := w.select fine left right b.limit b.target b.acc
    ((Nat.add_le_add_right c _).trans_lt many)
  have p := A.lo_pos k
  have ht : A.lo k ∈ A.interval k := A.center k ⟨by linarith,by linarith⟩
  have small : 2*A.lo k ≤ r := by linarith only [A.valid k,fine.cap k]
  have hits (e : G.edge) : ∃ X, Slice g O (A.lo k) η X ∧ Both s G.A G.B (G.l e) (G.m e) X := by
    obtain ⟨t,tb,Y,z,win⟩ := w.outer k e
    obtain ⟨v,hv,sl⟩ := z.slice (p.trans_le tb.1)
      (by linarith only [b.width,b.tiny]) b.width
    exact sel _ _ free e (mem_univ _) v (A.expand _ tb hv) ⟨Y,sl,win⟩ _ ht
  choose X loc win using hits
  have l := left.side b.big small ra (P:=X) (V:=G.edges) (labels:=G.l)
    (fun e _ => (win e).left)
  have h := right.side b.big small rb (P:=X) (V:=G.edges) (labels:=G.m)
    (fun e _ => (win e).right)
  have near (x) (hx : x ∈ G.edges) (y) (hy : y ∈ G.edges) :=
    near_plane (l.side p b.tiny (fun e _ => loc e)) (h.side p b.tiny (fun e _ => loc e))
      (fun e _ => (win e).tie) (b.list.pc.trans_le size) normal
      (b.plane.trans (mul_le_mul_of_nonneg_right size b.pe.le)) hx hy
  exact ⟨_,Comparisons.consecutive_of_ordered l.wins (l.ordered p ht (fun e _ => loc e) near),
    split_of_ordered h.wins (h.ordered p ht (fun e _ => loc e) near)⟩

end
end Voronoi.SixEdges
