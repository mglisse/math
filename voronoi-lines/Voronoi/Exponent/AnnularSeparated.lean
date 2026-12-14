import Voronoi.Exponent.AnnularComparisons

/-!
# Separated labels on annuli

At one common radius the strict comparisons on each role admit
a linear order, giving a degree-one vertex.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n m D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : Finset ℝ}

theorem Annular.select (w : Annular s G O g.T δ A) (fine : A.Fits ξ r)
    (left : Reference s g f O G.A Q K r ξ ε d) (right : Reference s g h O G.B R K r ξ ε d)
    (cap : r ≤ 1) (target : δ ≤ ξ) (acc : Accuracy K ξ η ε 1)
    (many : C.card + (Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2) < n) :
    ∃ k, (∀ t ∈ A.interval k, t ∉ C) ∧
      (∀ i j, Ready s f g O G.A K η ε (A.interval k) i j) ∧
      (∀ i j, Ready s h g O G.B K η ε (A.interval k) i j) := by
  let L : Finset ((G.I × G.I) ⊕ (G.J × G.J)) := univ
  let P : (G.I × G.I) ⊕ (G.J × G.J) → Fin n → Prop :=
    Sum.elim (fun p k => Ready s f g O G.A K η ε (A.interval k) p.1 p.2)
      (fun p k => Ready s h g O G.B K η ε (A.interval k) p.1 p.2)
  have total : C.card + L.card < (univ : Finset (Fin n)).card := by
    simpa [L,pow_two] using many
  have unique : ∀ j ∈ L, ∀ i ∈ Finset.univ, ∀ k ∈ Finset.univ, ¬ P j i → ¬ P j k → i = k := by
    rintro (p|p) _ i _ k _
    · exact left.compare w.left fine cap target acc p.1 p.2 i k
    · exact right.compare w.right fine cap target acc p.1 p.2 i k
  obtain ⟨k,_,free,ready⟩ := select_run total fine.candidates.disj unique
  exact ⟨k,free,fun i j => ready (.inl (i,j)) (mem_univ _),
    fun i j => ready (.inr (i,j)) (mem_univ _)⟩

theorem Annular.leaf (w : Annular s G O g.T δ A) (fine : A.Fits ξ r)
    (left : Reference s g f O G.A Q K r ξ ε d) (right : Reference s g h O G.B R K r ξ ε d)
    (b : Budget K μ σ m a r ξ δ η ε d)
    (cuts : AnnularCuts E q D) (many : D + (Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2) < n)
    (normal : Q-R = ‖Q-R‖ • g.N) (size : 1/K ≤ ‖Q-R‖) : G.Leaf := by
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
  exact separated (left.side b.big small ra (P:=X) (V:=G.edges) (labels:=G.l)
      (fun e _ => (win e).left))
    (right.side b.big small rb (labels:=G.m) (fun e _ => (win e).right))
    p ht b.tiny (fun e _ => loc e) (fun e _ => (win e).tie)
    (b.list.pc.trans_le size) normal (b.plane.trans (mul_le_mul_of_nonneg_right size b.pe.le))
    G.exists_edge G.pair

theorem Annular.separated (w : Annular s G O T δ A) (fine : A.Fits ξ r) (seed : Frame E)
    (left : Base s O G.A Q P (Frame.direction (Q-R)) K μ)
    (right : Base s O G.B R U (Frame.direction (Q-R)) K μ)
    (b : Budget K μ σ m a r ξ δ η ε d)
    (cuts : AnnularCuts E q D) (many : D + (Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2) < n)
    (size : 1/K ≤ ‖Q-R‖) (perp : inner ℝ (Q-R) T = 0) (unit : ‖T‖ = 1) : G.Leaf := by
  have pq := b.list.pc.trans_le size
  have p : inner ℝ (Frame.direction (Q-R)) T = 0 := by
    rw [Frame.direction,real_inner_smul_left,perp,mul_zero]
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes (Frame.dir_unit pq) unit p 0
  rw [← gn] at left right
  subst T
  obtain ⟨f,ra⟩ := left.reference b
  obtain ⟨h,rb⟩ := right.reference b
  exact w.leaf fine ra rb b cuts many (by rw [gn,← Frame.dir_eq pq]) size

end Voronoi.Exponent.Local
