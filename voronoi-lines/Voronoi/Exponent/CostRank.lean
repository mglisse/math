import Voronoi.Exponent.SmallCover

/-!
# Larger endpoints in a fixed range and the reduction to stars
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

def Chain (u : Node S N) (A : Annuli n κ) (ζ : ℝ) (x y : S.label) :=
  u.Packed A x y ∧ ∀ k, A.hi k ≤ ζ*u.cost y

structure Comparable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n l : ℕ) (η α θ ζ K : ℝ) (χ : Option ℕ := none) : Prop where
  apply : ∀ {S : Sample E χ} {N : E} {o : Finset S.label} {u : Node S N}
    {κ : ℝ} {A : Annuli n κ} {F : S.label → S.label → Prop} {d : ℝ},
    Prepared S N α θ o → K ≤ κ → 0 < d →
    (∀ ⦃x y⦄, F x y → Chain u A ζ x y ∧ u.cost x ≤ u.cost y ∧
      η*d ≤ u.cost y ∧ u.cost y ≤ d) → Sparse univ F q l

/-- A bound for restrictions to a single range of larger sizes. -/
def Banded (u : Node S N) (F : S.label → S.label → Prop) (q l : ℕ) (η : ℝ) :=
  ∀ (T : S.label → S.label → Prop) {d : ℝ}, 0 < d →
    (∀ ⦃x y⦄, T x y → F x y ∧ η*d ≤ u.cost y ∧ u.cost y ≤ d) → Sparse univ T q l

/-- After the direction choices, each label needs two ordinary bands.
The remaining edges have bounded degree on their larger side. -/
structure Disparate (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n l : ℕ) (η θ ζ K : ℝ) (χ : Option ℕ := none) : Prop where
  apply : ∀ {S : Sample E χ} {N : E} {o : Finset S.label} {u : Node S N}
    {κ α : ℝ} {A : Annuli n κ} {F : S.label → S.label → Prop} {a c : Fin (S.k+2)} {t : ℕ},
    Prepared S N α θ o → K ≤ κ → RoleGraph S F a c →
    (∀ ⦃x y⦄, F x y → Chain u A ζ x y ∧ u.cost x ≤ u.cost y) →
    Banded u F q t η → Sparse univ F q (l*(3*t+2))

def firstN (le : m ≤ n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => i.castLE le) fun _ _ h => h

theorem Chain.take (r : Chain u A ζ x y) (le : m ≤ n) :
    Chain u (A.select (firstN le)) ζ x y :=
  ⟨r.1.select _,fun k => r.2 (firstN le k)⟩

theorem large_costs
    (low : Comparable E q m l η α θ ζ K χ) (high : Disparate E q D L η θ ζ K χ)
    (s : Prepared S N α θ o) (gap : K ≤ κ) (lm : m ≤ n) (ld : D ≤ n)
    (cover : ∀ ⦃x y⦄, F x y → u.Packed A x y ∧
      ∀ k, A.hi k ≤ ζ*max (u.cost x) (u.cost y)) :
    Sparse univ F q (16*(L*(3*l+2))) := by
  let G := fun x y => either F x y ∧ u.cost x ≤ u.cost y
  have cg ⦃x y⦄ (e : G x y) : Chain u A ζ x y := by
    rcases e with ⟨h|h,le⟩
    · obtain ⟨v,t⟩ := cover h
      exact ⟨v,fun k => by simpa only [max_eq_right le] using t k⟩
    · obtain ⟨v,t⟩ := cover h
      exact ⟨v.symm,fun k => by simpa only [max_eq_left le] using t k⟩
  have sub : Sparse univ G q (16*(L*(3*l+2))) := by
    refine Sample.by_roles (fun _ _ g => (cg g).1.diff) ?_
    intro r t ne
    refine high.apply s gap (a:=r) (c:=t) ⟨ne,fun _ _ g => ⟨g.1,g.2.1⟩⟩
      (u:=u) (A:=A.select (firstN ld)) (fun _ _ g => ⟨(cg g.2.2).take ld,g.2.2.2⟩) ?_
    intro T d pd b
    refine low.apply s gap pd (u:=u) (A:=A.select (firstN lm)) ?_
    intro x y g
    obtain ⟨h,v⟩ := b g
    exact ⟨(cg h.2.2).take lm,h.2.2.2,v⟩
  refine sub.reorder ?_
  intro x y h
  exact (le_total (u.cost x) (u.cost y)).imp (fun a => ⟨.inl h,a⟩) fun a => ⟨.inr h,a⟩

end Voronoi.Exponent.NearFoot
