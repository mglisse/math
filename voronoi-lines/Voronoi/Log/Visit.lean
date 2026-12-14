import Voronoi.Log.ChordSides

/-!
# A strict two-site win whose lifted chord crosses the separating plane
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Gate

open Set Exponent.Nearest LiftedSlice
open scoped unitInterval RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {i j k l : α}
variable {G : Gate E} {P Q X Y : E} {u v t L H : ℝ} {S : Set E}

noncomputable def level (G : Gate E) (i j : Site E) (X : E) :=
  G.height (i.foot X) (j.foot X)

noncomputable def angle (G : Gate E) (i j : Site E) (X : E) :=
  (G.proj (G.crossing (i.foot X) (j.foot X))).re

structure Visit (G : Gate E) (A : α → Site E) (V : Finset α)
    (s : α → Bool) (i j : α) (X : E) : Prop extends Win A V s i j X where
  cuts : G.Cuts ((A i).foot X) ((A j).foot X)
  base : 2 * inner ℝ X G.O - 2*(A i).score X ≤ G.low
  high : G.low < G.level (A i) (A j) X
  avoids : inner ℝ (G.crossing ((A i).foot X) ((A j).foot X) - G.O) G.f.N ≤ 0

namespace Visit

variable {W : Finset α} (w : G.Visit A V s i j X) (sk : Skew A)

theorem shrink (w : G.Visit A V s i j X) (sub : W ⊆ V) (m : i ∈ W) (n : j ∈ W) :
    G.Visit A W s i j X :=
  ⟨⟨m,n,w.diff,w.tie,fun k h => w.strict k (sub h),w.first,w.second⟩,
    w.cuts,w.base,w.high,w.avoids⟩

theorem clear (w : G.Visit A V s i j X) (sk : Skew A) (lo : G.low < H)
    (eq : (w.chord sk).height u = H) : G.Clear ((w.chord sk).point u) :=
  clear_all (w.chord sk) w.base w.cuts w.avoids lo eq

theorem center (w : G.Visit A V s i j X) (sk : Skew A) :
    G.Clear (G.crossing ((A i).foot X) ((A j).foot X)) :=
  w.clear sk (u:=G.weight ((A i).foot X) ((A j).foot X)) w.high rfl

theorem axis (w : G.Visit A V s i j X) (sk : Skew A) :
    (G.proj (G.crossing ((A i).foot X) ((A j).foot X))).im = 0 :=
  (w.center sk).sign.2.2.mpr w.cuts.at_zero

theorem both (w : G.Visit A V s i j X) (sk : Skew A) (r : G.Visit A V s k l Y)
    (lo : G.low < H) (hu : u ∈ I) (hv : v ∈ I)
    (cx : (w.chord sk).height u = H) (cy : (r.chord sk).height v = H)
    (eq : G.proj ((w.chord sk).point u) = G.proj ((r.chord sk).point v)) :
    (0 ≤ (G.proj ((w.chord sk).point u)).im → i = k) ∧
    ((G.proj ((w.chord sk).point u)).im ≤ 0 → j = l) := by
  obtain ⟨a,b⟩ := ends (w.chord sk) (r.chord sk) w.cuts r.cuts lo w.base r.base
    hu hv cx cy (w.clear sk lo cx) (r.clear sk lo cy) eq
  exact ⟨fun h => by_contra fun n => sk.disjoint _ _ n _ _ (a h),
    fun h => by_contra fun n => sk.disjoint _ _ n _ _ (b h)⟩

theorem unique (w : G.Visit A V s i j X) (sk : Skew A) (r : G.Visit A V s k l Y)
    (lev : G.level (A i) (A j) X = G.level (A k) (A l) Y)
    (ang : G.angle (A i) (A j) X = G.angle (A k) (A l) Y) : i = k ∧ j = l := by
  obtain ⟨a,b⟩ := w.both sk r w.high (Set.Ioo_subset_Icc_self w.cuts.open_seg)
    (Set.Ioo_subset_Icc_self r.cuts.open_seg) rfl lev.symm
    (Complex.ext ang ((w.axis sk).trans (r.axis sk).symm))
  exact ⟨a (w.axis sk).ge,b (w.axis sk).le⟩

end Visit

theorem through (G : Gate E) (i j : Site E) (B : ℝ → E) (c : Continuous B)
    (cuts : ∀ t, G.Cuts (i.foot (B t)) (j.foot (B t)))
    (safe : ∀ t, G.Clear (G.crossing (i.foot (B t)) (j.foot (B t)))) :
    Continuous (fun t => G.level i j (B t)) ∧ Continuous (fun t => G.angle i j (B t)) := by
  have a := (foot_continuous i).comp c
  have b := (foot_continuous j).comp c
  have weight : Continuous (fun t => G.weight (i.foot (B t)) (j.foot (B t))) := by
    have d : Continuous G.dist :=
      (continuous_id.sub continuous_const).inner continuous_const
    exact (d.comp a).div ((d.comp a).sub (d.comp b)) fun t => (cuts t).margin.ne'
  have cross : Continuous (fun t => G.crossing (i.foot (B t)) (j.foot (B t))) :=
    ((continuous_const.sub weight).smul a).add (weight.smul b)
  refine ⟨?_,Complex.continuous_re.comp (G.continuous.comp_continuous cross safe)⟩
  exact ((continuous_const.sub weight).mul (a.norm.pow 2)).add (weight.mul (b.norm.pow 2))

end Gate

end Voronoi.Log
