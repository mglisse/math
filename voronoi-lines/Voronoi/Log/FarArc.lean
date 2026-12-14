import Voronoi.Log.FixedFar
import Voronoi.Log.Blocks

/-!
# Five edges on a short arc with separated contacts and a prescribed coordinate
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

namespace Distant

theorem arc_select [Fintype α] [Fintype β] {A : α → Site E} {B : β → Site E}
    {V : Finset ι} {l : ι → α} {m : ι → β} {C : Finset ℝ}
    (Z : Finset ℕ) (sub : Z ⊆ Finset.range n)
    (wins : BipartiteWins s O U W A B V l m n σ a)
    (left : Reference s g f O A Q K r ξ ε d) (right : Reference s g h O B R K r ξ ε d)
    (list : Samples n ξ δ c K r σ a) (limit : r ≤ 1) (lo : c ≤ v) (hi : v ≤ K)
    (line : U = v • g.T) (size : ‖W‖ ≤ K) (target : δ ≤ ξ) (acc : Accuracy K ξ η ε 1)
    (many : C.card + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < Z.card) :
    ∃ k ∈ Z, (∀ t ∈ span a v k, t ∉ C) ∧
      (∀ i j, Ready s f g O A K η ε (span a v k) i j) ∧
      (∀ i j, Ready s h g O B K η ε (span a v k) i j) := by
  classical
  let L : Finset ((α × α) ⊕ (β × β)) := Finset.univ
  let P : (α × α) ⊕ (β × β) → ℕ → Prop :=
    Sum.elim (fun p k => Ready s f g O A K η ε (span a v k) p.1 p.2)
      (fun p k => Ready s h g O B K η ε (span a v k) p.1 p.2)
  have total : C.card + L.card < Z.card := by
    simpa [L,pow_two] using many
  have unique : ∀ j ∈ L, ∀ i ∈ Z, ∀ k ∈ Z,
      ¬ P j i → ¬ P j k → i = k := by
    rintro (p|p) _ i hi' k hk
    · exact left.test list limit lo hi line size target acc wins.left p.1 p.2 _ (sub hi') _ (sub hk)
    · exact right.test list limit lo hi line size target acc wins.right p.1 p.2 _ (sub hi') _ (sub hk)
  obtain ⟨k,hk,free,ready⟩ := select_run total (Tight.restrict (list.candidates (list.pc.trans_le lo)) sub).disj unique
  exact ⟨k,hk,free,fun i j => ready (.inl (i,j)) (Finset.mem_univ _),
    fun i j => ready (.inr (i,j)) (Finset.mem_univ _)⟩

theorem arc (φ : Site E → Site E) (budget : Uniform K μ σ n a)
    (wins : BipartiteWins s O U W (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m n σ a)
    (left : Base s O (φ ∘ G.A) Q P g.N K μ) (right : Base s O (φ ∘ G.B) R T g.N K μ)
    (normal : 1/K ≤ ‖Q-R‖) (axis : Q-R = ‖Q-R‖ • g.N)
    (low : 1/K ≤ ‖U‖) (high : ‖U‖ ≤ K) (size : ‖W‖ ≤ K) (dir : U = ‖U‖ • g.T)
    (cuts : CutBound s (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m D)
    (z : Display (Has G)) (Y : Finset (Fin n))
    (mid : ∀ i ∈ Y, z.Bracket (slope s g O g.T (a i.val*‖U‖) ∘ φ ∘ S.L)
      (slope s g O g.T (a i.val*‖U‖) ∘ φ ∘ S.L)) : Y.card ≤ defects q D := by
  by_contra! hY
  obtain ⟨r,ξ,δ,η,ε,d,b⟩ := budget
  obtain ⟨f,ra⟩ := left.reference b
  obtain ⟨h,rb⟩ := right.reference b
  obtain ⟨C,count,cut⟩ := cuts g O n a ‖U‖ η
  let Z := Y.image Fin.val
  have sub : Z ⊆ Finset.range n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  have many : C.card + (Fintype.card G.I ^2 + Fintype.card G.J ^2) < Z.card := by
    unfold Z
    rw [card_image_of_injective _ Fin.val_injective]
    exact ((Nat.add_le_add_right count _).trans (size_far G D)).trans_lt hY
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
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  exact OrderedWins.separated φ (ra.side b.big tiny' ready (P:=Y') (V:=G.edges) (labels:=G.l)
      (fun z hz => (p z hz).left))
    (rb.side b.big tiny' ready' (labels:=G.m) (fun z hz => (p z hz).right))
    pt ht b.pe b.acc.ne b.tiny loc (fun z hz => (p z hz).tie) (b.list.pc.trans_le normal)
    axis (b.plane.trans (mul_le_mul_of_nonneg_right normal b.pe.le)) z (mid j hj)


theorem panel (φ : Site E → Site E) (budget : Uniform K μ σ n a) (seed : Frame E)
    (normal : 1/K ≤ ‖Q-R‖) (perp : inner ℝ (Q-R) U = 0)
    (low : 1/K ≤ ‖U‖) (high : ‖U‖ ≤ K) (size : ‖W‖ ≤ K)
    (data : ∀ G, C G →
      BipartiteWins s O U W (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m n σ a ∧
      Base s O (φ ∘ G.A) Q P (Frame.direction (Q-R)) K μ ∧
      Base s O (φ ∘ G.B) R T (Frame.direction (Q-R)) K μ ∧
      CutBound s (φ ∘ G.A) (φ ∘ G.B) G.edges G.l G.m D) :
    Panel C (Fin n) (defects q D) := by
  obtain ⟨r,ξ,δ,η,ε,d,b⟩ := budget
  have pq := b.list.pc.trans_le normal
  have pu := b.list.pc.trans_le low
  have p : inner ℝ (Frame.direction (Q-R)) (Frame.direction U) = 0 := by
    rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
      perp,mul_zero,mul_zero]
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes (Frame.dir_unit pq) (Frame.dir_unit pu) p 0
  have dir : U = ‖U‖ • g.T := by rw [gt,← Frame.dir_eq pu]
  have axis : Q-R = ‖Q-R‖ • g.N := by rw [gn,← Frame.dir_eq pq]
  let key := fun i : Fin n => slope s g O g.T (a i.val*‖U‖) ∘ φ ∘ S.L
  refine ⟨key,key,?_⟩
  intro G h
  obtain ⟨wins,left,right,cuts⟩ := data G h
  rw [← gn] at left right
  exact arc φ ⟨_,_,_,_,_,_,b⟩ wins left right normal axis low high size dir cuts

end Distant

end Voronoi.Log
