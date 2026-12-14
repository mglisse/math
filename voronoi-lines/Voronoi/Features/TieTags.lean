import Voronoi.Features.MaximalTie

/-!
# A uniform bound on unrestricted equality pieces
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

open RealAlgebra.Context

/-- All ties of bounded lists, without inequalities on any competitors. -/
theorem equal_formula {A W R : Type*} [CommRing R] {D : RealAlgebra.Context A W R}
    {X : A → W → R3} (p : D.vector X) {n : ℕ} (u : A → Single n) :
    D.formula (fun a z => X a z ∈ ties (u a).L (u a).V) := by
  let ι (a : A) := (u a).ι
  unfold ties
  simp only [Set.mem_setOf_eq]
  refine formula.bounded (ι:=ι) (fun a => (u a).V) (fun a => (u a).small)
    (fun a => (u a).i) ?_
  intro i
  exact formula.bounded (ι:=ι) (fun a => (u a).V) (fun a => (u a).small)
    (fun a => (u a).i) fun j =>
    (p.score (fun a => (u a).L (i a))).eq (p.score (fun a => (u a).L (j a)))

theorem tie_tags (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ {α : Type} [Nonempty α] (L : α → Site R3),
    ∃ tag : Finset α → R3 → Fin m, ∀ T : Finset α, T.card ≤ n → ∀ x y,
      x ∈ ties L T → tag T x = tag T y → JoinedIn (ties L T) x y := by
  obtain ⟨m,pos,g⟩ := space_bound (A:=Single n) (P:=fun a x => x ∈ ties a.L a.V)
    (equal_formula (xyz_poly (Single n)) id)
  refine ⟨m,pos,?_⟩
  intro α inh L
  obtain ⟨a⟩ := inh
  haveI : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  have p (T : Finset α) (h : T.card ≤ n) := g ⟨α,T,h,L,a,a⟩
  choose! tag use using p
  exact ⟨tag,use⟩

variable [Fintype α] {m : ℕ}

noncomputable def active (L : α → Site E) :=
  Finset.univ.filter fun T => ∃ x, Exact L T x

omit [Fintype α] in
noncomputable def tickets (M : Finset (Finset α)) (m : ℕ) :
    Finset (Finset α × Finset α × Fin m) :=
  M.biUnion fun T => {T} ×ˢ (T.powerset ×ˢ Finset.univ)

theorem ticket_bound (g : Generic L) :
    (tickets (active L) m).card ≤ (active L).card * (16*m) := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => 16*m) ?_).trans_eq (by simp)
  intro T ht
  obtain ⟨x,h⟩ := (mem_filter.mp ht).2
  have pw : (2:ℕ)^T.card ≤ 2^4 := Nat.pow_le_pow_right (by decide) (g.bound _ _ h)
  simp only [card_product,Finset.card_singleton,card_powerset,card_univ,
    Fintype.card_fin,one_mul]
  exact Nat.mul_le_mul_right _ pw

end Voronoi.Exponent.Nearest
