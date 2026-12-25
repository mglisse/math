import Voronoi.Log.FarArc
import Voronoi.SixEdges.Slice

/-!
# One common order from separated contacts on a high arc
-/

namespace Voronoi.TallBlocks

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}

open Set Local Log Log.Distant
variable {s : Scale E} {O T P U Q R W : E} {g : Frame E} {σ μ : ℝ} {a : ℕ → ℝ}

theorem arc (φ : Site E → Site E) (budget : Uniform K μ σ n a)
    (wins : BipartiteWins s O U W (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m n σ a)
    (left : Base s O (φ ∘ G.A) Q P g.N K μ) (right : Base s O (φ ∘ G.B) R T g.N K μ)
    (normal : 1/K ≤ ‖Q-R‖) (axis : Q-R = ‖Q-R‖ • g.N)
    (low : 1/K ≤ ‖U‖) (high : ‖U‖ ≤ K) (size : ‖W‖ ≤ K) (dir : U = ‖U‖ • g.T)
    (cuts : CutBound s (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m D)
    (many₀ : Log.defects q D < n) : SixEdges.Blocks G := by
  obtain ⟨r,ξ,δ,η,ε,d,b⟩ := budget
  obtain ⟨f,ra⟩ := left.reference b
  obtain ⟨h,rb⟩ := right.reference b
  obtain ⟨C,count,cut⟩ := cuts g O n a ‖U‖ η
  let Z := Finset.range n
  have sub : Z ⊆ Finset.range n := Finset.Subset.refl _
  have many : C.card + (Fintype.card G.I ^2 + Fintype.card G.J ^2) < Z.card := by
    rw [show Z = Finset.range n from rfl,card_range]
    exact ((Nat.add_le_add_right count _).trans (size_far G D)).trans_lt many₀
  obtain ⟨k,hk,free,ready,ready'⟩ :=
    arc_select Z sub wins ra rb b.list b.limit low high dir size b.target b.acc many
  obtain ⟨pt,inc,tiny'⟩ := b.list.center low high k
  have ht : a k*‖U‖ ∈ span a ‖U‖ k := inc ⟨by linarith,by linarith⟩
  have hit (z : G.edge) (hz : z ∈ G.edges) :
      ∃ X, Slice g O (a k*‖U‖) η X ∧ Both s (φ ∘ G.A) (φ ∘ G.B) (G.l z) (G.m z) X := by
    obtain ⟨X,arc,win⟩ := wins.later k (sub hk) z hz
    obtain ⟨x,hx,p⟩ := (b.list.along low dir size (sub hk) arc).slice pt
      (by linarith only [b.width,b.tiny]) b.width
    exact cut k (sub hk) free z hz x hx _ ht ⟨X,p,win⟩
  choose! Y' loc p using hit
  have l := ra.side b.big tiny' ready (P:=Y') (V:=G.edges) (labels:=G.l)
    (fun z hz => (p z hz).left)
  have h := rb.side b.big tiny' ready' (P:=Y') (V:=G.edges) (labels:=G.m)
    (fun z hz => (p z hz).right)
  have near (x) (hx : x ∈ G.edges) (y) (hy : y ∈ G.edges) :=
    near_plane (l.side pt b.tiny loc) (h.side pt b.tiny loc)
      (fun z hz => (p z hz).tie) (b.list.pc.trans_le normal) axis
      (b.plane.trans (mul_le_mul_of_nonneg_right normal b.pe.le)) hx hy
  exact ⟨_,Comparisons.consecutive_of_ordered l.wins (l.ordered pt ht loc near),
    SixEdges.split_of_ordered h.wins (h.ordered pt ht loc near)⟩

end
end Voronoi.TallBlocks
