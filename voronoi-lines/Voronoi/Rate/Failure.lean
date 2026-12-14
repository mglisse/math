import Voronoi.Rate.Lex

/-!
# From a slowly moving choice to motion of all witnesses
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent

namespace Forward

variable {β : Type}
variable {P : ℝ → R3 → Prop} {O : β → R3 → R3}
variable {X Y : R3} {p u v K δ : ℝ}


def Near (O : β → R3 → R3) (δ : ℝ) (X Y : R3) := ∀ i, ‖O i X - O i Y‖ ≤ δ

def Bad (P : ℝ → R3 → Prop) (O : β → R3 → R3) (δ t u : ℝ) (X : R3) :=
  t ≤ u ∧ P t X ∧ ¬∃ Y, P u Y ∧ Near O δ X Y

/-- Only consider failures within a factor two of the infimum of all
failure times starting from this fiber. No minimum need be attained. -/
def Early (P : ℝ → R3 → Prop) (O : β → R3 → R3) (δ t : ℝ) (X : R3) :=
  ∃ u, Bad P O δ t u X ∧ ∀ v, (∃ Y, Bad P O δ t v Y) → u ≤ 2*v

def Pick (P : ℝ → R3 → Prop) (O : β → R3 → R3) (δ t : ℝ) :=
  First (closure {X | Early P O δ t X})

def Transfers (P : ℝ → R3 → Prop) (O : β → R3 → R3) (δ u v : ℝ) :=
  ∀ x ∈ Icc u v, ∀ X, P x X → ∀ y ∈ Icc x v, ∃ Y, P y Y ∧ Near O δ X Y

def Moves (F : ℝ → R3 → Prop) (O : β → R3 → R3) (δ u v : ℝ) :=
  ∀ x ∈ Icc u v, ∀ X, F x X → ∀ y ∈ Icc u v, ∃ Y, F y Y ∧ Near O δ X Y

theorem Near.symm (h : Near O δ X Y) : Near O δ Y X := fun i =>
  (norm_sub_rev (O i Y) (O i X)).le.trans (h i)

theorem Near.trans {Z : R3} {ε : ℝ} (h : Near O δ X Y) (r : Near O ε Y Z) :
    Near O (δ+ε) X Z := fun i =>
  (norm_sub_le_norm_sub_add_norm_sub _ (O i Y) _).trans (add_le_add (h i) (r i))

theorem early_in : {X | Early P O δ t X} ⊆ {X | P t X} := by
  rintro X ⟨_,bad,_⟩
  exact bad.2.1

theorem pick_exists (pos : 0 < t) (b : Bornology.IsBounded {X | P t X})
    (fail : Bad P O δ t u X) : ∃ Z, Pick P O δ t Z := by
  let T := {v | ∃ Y, Bad P O δ t v Y}
  have ne : T.Nonempty := ⟨u,X,fail⟩
  have bd : t ∈ lowerBounds T := fun _ ⟨_,h⟩ => h.1
  have a : 0 < sInf T := pos.trans_le (le_csInf ne bd)
  obtain ⟨v,hv,m⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf T < 2*sInf T)
  obtain ⟨Y,hy⟩ := hv
  apply first_exists ((b.subset early_in).isCompact_closure)
  exact ⟨Y,subset_closure ⟨v,hy,fun z hz => by
    linarith only [m,csInf_le (show BddBelow T from ⟨t,bd⟩) (show z ∈ T from hz)]⟩⟩

theorem picked_bound (cont : ∀ i, Continuous (O i))
    (bound : ∀ X, P t X → ∀ i, ‖O i X‖ ≤ K)
    (pick : Pick P O δ t X) (i : β) : ‖O i X‖ ≤ K := by
  have sub : {Y | Early P O δ t Y} ⊆ {Y | ‖O i Y‖ ≤ K} :=
    fun Y h => bound Y (early_in h) i
  exact closure_minimal sub (isClosed_le (cont i).norm continuous_const) pick.1

theorem transfer [Fintype β] (cont : ∀ i, Continuous (O i))
    (bnd : ∀ t, Bornology.IsBounded {X | P t X})
    (pu : 0 < u) (pp : 0 < p) (le : 9/p ≤ δ)
    (moves : Moves (Pick P O δ) O (3/p) u (2*v)) :
    Transfers P O δ u v := by
  intro x hx X ok y hy
  by_contra miss
  have fail : Bad P O δ x y X := ⟨hy.1,ok,miss⟩
  have px := pu.trans_le hx.1
  obtain ⟨U,pick⟩ := pick_exists px (bnd _) fail
  have d : 0 < 3/p := by positivity
  obtain ⟨W,⟨z,bad,early⟩,left⟩ := approx pick.1 cont d
  have e := early y ⟨X,fail⟩
  have hx' : x ∈ Icc u (2*v) := ⟨hx.1,by linarith only [hx.2,px]⟩
  have hz : z ∈ Icc u (2*v) := ⟨hx.1.trans bad.1,by linarith only [hy.2,e]⟩
  obtain ⟨V,endpt,mid⟩ := moves x hx' U pick z hz
  obtain ⟨Z,hz,rt⟩ := approx (closure_mono early_in endpt.1) cont d
  have g := Near.trans (Near.trans (Near.symm left) mid) rt
  exact bad.2.2 ⟨Z,hz,fun i => (g i).trans (le_trans (le_of_eq (by ring)) le)⟩

end Forward


end Voronoi.Rate
