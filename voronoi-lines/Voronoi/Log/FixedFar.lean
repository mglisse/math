import Voronoi.Log.SortedWins

/-!
# The separated annular test with one predetermined common slope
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

namespace Distant

theorem select {C : Finset ℝ} (Y : Finset (Fin n)) (w : Annular s G O g.T δ A) (fine : A.Fits ξ r)
    (left : Reference s g f O G.A Q K r ξ ε d) (right : Reference s g h O G.B R K r ξ ε d)
    (cap : r ≤ 1) (target : δ ≤ ξ) (acc : Accuracy K ξ η ε 1)
    (many : C.card + (Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2) < Y.card) :
    ∃ k ∈ Y, (∀ t ∈ A.interval k, t ∉ C) ∧
      (∀ i j, Ready s f g O G.A K η ε (A.interval k) i j) ∧
      (∀ i j, Ready s h g O G.B K η ε (A.interval k) i j) := by
  let L : Finset ((G.I × G.I) ⊕ (G.J × G.J)) := univ
  let P : (G.I × G.I) ⊕ (G.J × G.J) → Fin n → Prop :=
    Sum.elim (fun p k => Ready s f g O G.A K η ε (A.interval k) p.1 p.2)
      (fun p k => Ready s h g O G.B K η ε (A.interval k) p.1 p.2)
  have total : C.card + L.card < Y.card := by
    simpa [L,pow_two] using many
  have unique : ∀ j ∈ L, ∀ i ∈ Y, ∀ k ∈ Y, ¬ P j i → ¬ P j k → i = k := by
    rintro (p|p) _ i _ k _
    · exact left.compare w.left fine cap target acc p.1 p.2 i k
    · exact right.compare w.right fine cap target acc p.1 p.2 i k
  obtain ⟨k,hk,free,ready⟩ := select_run total
    (Tight.restrict fine.candidates (subset_univ Y)).disj unique
  exact ⟨k,hk,free,fun i j => ready (.inl (i,j)) (mem_univ _),
    fun i j => ready (.inr (i,j)) (mem_univ _)⟩

theorem annular (w : Annular s G O g.T δ A) (fine : A.Fits ξ r)
    (left : Reference s g f O G.A Q K r ξ ε d) (right : Reference s g h O G.B R K r ξ ε d)
    (b : Budget K μ σ m a r ξ δ η ε d)
    (cuts : AnnularCuts E q D)
    (normal : Q-R = ‖Q-R‖ • g.N) (size : 1/K ≤ ‖Q-R‖)
    (z : Display (Has G)) (Y : Finset (Fin n))
    (mid : ∀ i ∈ Y, z.Bracket (slope s g O g.T (A.lo i) ∘ S.L)
      (slope s g O g.T (A.lo i) ∘ S.L)) : Y.card ≤ defects q D := by
  by_contra! hY
  obtain ⟨C,c,sel⟩ := cuts.sep G s g O η
  obtain ⟨k,hk,free,ra,rb⟩ := select Y w fine left right b.limit b.target b.acc
    (((Nat.add_le_add_right c _).trans (size_far G D)).trans_lt hY)
  have p := A.lo_pos k
  have ht : A.lo k ∈ A.interval k := A.center k ⟨by linarith,by linarith⟩
  have small : 2*A.lo k ≤ r := by linarith only [A.valid k,fine.cap k]
  have hits (e : G.edge) : ∃ X, Slice g O (A.lo k) η X ∧ Both s G.A G.B (G.l e) (G.m e) X := by
    obtain ⟨t,tb,Y,z,win⟩ := w.outer k e
    obtain ⟨v,hv,sl⟩ := z.slice (p.trans_le tb.1)
      (by linarith only [b.width,b.tiny]) b.width
    exact sel _ _ free e (mem_univ _) v (A.expand _ tb hv) ⟨Y,sl,win⟩ _ ht
  choose X loc win using hits
  exact OrderedWins.separated id (left.side b.big small ra (P:=X) (V:=G.edges) (labels:=G.l)
      (fun e _ => (win e).left))
    (right.side b.big small rb (labels:=G.m) (fun e _ => (win e).right))
    p ht b.pe b.acc.ne b.tiny (fun e _ => loc e) (fun e _ => (win e).tie)
    (b.list.pc.trans_le size) normal (b.plane.trans (mul_le_mul_of_nonneg_right size b.pe.le))
    z (mid k hk)

structure FarTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q D : ℕ) (K ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  block : ∀ {S : Sample E} {G : TestGraph S q} {s : Scale E} {O : E} {g : Frame E} {κ : ℝ} {n : ℕ} {A : Annuli n κ},
    Annular s G O g.T ε A → Fine A ε → ∀ {Q P R U : E},
    Base s O G.A Q P g.N K ε →
    Base s O G.B R U g.N K ε →
    1/K ≤ ‖Q-R‖ → Q-R = ‖Q-R‖ • g.N →
    ∀ z : Display (Has G), ∀ Y : Finset (Fin n),
      (∀ i ∈ Y, z.Bracket (slope s g O g.T (A.lo i) ∘ S.L)
        (slope s g O g.T (A.lo i) ∘ S.L)) → Y.card ≤ defects q D

theorem uniform (cuts : AnnularCuts E q D) (big : 1 ≤ K) :
    ∃ ε, FarTest E q D K ε := by
  obtain ⟨a,μ,σ,r,ξ,δ,η,e,d,b⟩ := budget_exists 1 big
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  have pm := b.pm
  let ε := min μ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ μ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,y.trans b.limit,?_⟩
  intro S G s O g κ n A w fine Q P R U l t size normal
  obtain ⟨f,ra⟩ := (l.grow x).reference b
  obtain ⟨h,rb⟩ := (t.grow x).reference b
  exact annular (w.grow u) (fine.grow p (u.trans b.target) b.list.tiny y)
    ra rb b cuts normal size

end Distant

end Voronoi.Log
