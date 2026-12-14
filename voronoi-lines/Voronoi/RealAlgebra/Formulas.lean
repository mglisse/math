import Voronoi.RealAlgebra.Context

/-!
# Boolean combinations, bounded families and real quantifiers
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

namespace Context

variable {A W : Type*}
variable {D : Context A W R} {f g : A → W → ℝ} {F G : A → W → Prop}

theorem fixed (D : Context A W R) (P : A → Prop) : D.formula (fun a _ => P a) :=
  ⟨∅,fun _ _ _ _ => Iff.rfl⟩

namespace formula

theorem congr (p : D.formula F) (h : ∀ a w, F a w ↔ G a w) : D.formula G :=
  (show F = G from funext fun a => funext fun w => propext (h a w)) ▸ p

theorem and (p : D.formula F) (q : D.formula G) :
    D.formula (fun a w => F a w ∧ G a w) := by
  obtain ⟨U,u⟩ := p
  obtain ⟨V,v⟩ := q
  exact ⟨U ∪ V,fun a x y h => and_congr (u a x y h.left) (v a x y h.right)⟩

theorem or (p : D.formula F) (q : D.formula G) :
    D.formula (fun a w => F a w ∨ G a w) := by
  obtain ⟨U,u⟩ := p
  obtain ⟨V,v⟩ := q
  exact ⟨U ∪ V,fun a x y h => or_congr (u a x y h.left) (v a x y h.right)⟩

theorem imp (p : D.formula F) (q : D.formula G) :
    D.formula (fun a w => F a w → G a w) := by
  obtain ⟨U,u⟩ := p
  obtain ⟨V,v⟩ := q
  exact ⟨U ∪ V,fun a x y h => imp_congr (u a x y h.left) (v a x y h.right)⟩

theorem not (p : D.formula F) : D.formula (fun a w => ¬ F a w) := by
  obtain ⟨U,u⟩ := p
  exact ⟨U,fun a x y h => (u a x y h).not⟩

theorem all {ι : Type*} [Fintype ι] {P : A → W → ι → Prop}
    (p : ∀ i, D.formula (fun a w => P a w i)) :
    D.formula (fun a w => ∀ i, P a w i) := by
  unfold formula at p
  choose U step using p
  exact ⟨univ.biUnion U,fun a x y h => forall_congr' fun i =>
    step i a x y (h.mono fun _ hw => Finset.mem_biUnion.mpr ⟨i,mem_univ _,hw⟩)⟩

theorem bounded {ι : A → Type*} (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ n)
    (base : ∀ a, ι a) {P : ∀ a, W → ι a → Prop}
    (p : ∀ i : (∀ a, ι a), D.formula (fun a w => P a w (i a))) :
    D.formula (fun a w => ∀ j ∈ V a, P a w j) := by
  let i (a : A) (j : Fin n) : ι a :=
    if h : j.val < (V a).card then ((V a).equivFin.symm ⟨j,h⟩).val else base a
  have full (a) (k) (hk : k ∈ V a) : ∃ j, i a j = k := by
    let r := (V a).equivFin ⟨k,hk⟩
    refine ⟨r.castLE (small a),?_⟩
    simp only [i,Fin.val_castLE,dif_pos r.isLt]
    exact congrArg Subtype.val ((V a).equivFin.symm_apply_apply ⟨k,hk⟩)
  have f : D.formula (fun a w => ∀ j, i a j ∈ V a → P a w (i a j)) :=
    all fun j => (D.fixed (fun a => i a j ∈ V a)).imp (p (fun a => i a j))
  refine f.congr ?_
  intro a w
  constructor
  · intro h k hk
    obtain ⟨j,rfl⟩ := full _ _ hk
    exact h j hk
  · exact fun h j m => h _ m

theorem exists_real {F : A → W → ℝ → Prop}
    (p : D.next.formula (fun a w => F a w.1 w.2)) :
    D.formula (fun a w => ∃ z, F a w z) := by
  obtain ⟨U,u⟩ := p
  obtain ⟨T,proj⟩ := projection U
  have move (a : A) (x y : W) (h : Agrees T (D.read a x) (D.read a y))
      (ex : ∃ z, F a x z) : ∃ z, F a y z := by
    obtain ⟨z,g⟩ := ex
    obtain ⟨w,e⟩ := proj h z
    exact ⟨w,(u a (x,z) (y,w) e).mp g⟩
  exact ⟨T,fun a x y h => ⟨move a x y h,move a y x h.symm⟩⟩

theorem forall_real {F : A → W → ℝ → Prop}
    (p : D.next.formula (fun a w => F a w.1 w.2)) :
    D.formula (fun a w => ∀ z, F a w z) := by
  simpa only [not_exists,not_not] using
    (exists_real (D:=D) (F:=fun a w x => ¬ F a w x) p.not).not

end formula

theorem scalar.abs_le (p : D.scalar f) (q : D.scalar g) :
    D.formula (fun a w => |f a w| ≤ g a w) :=
  ((q.neg.le p).and (p.le q)).congr (fun _ _ => _root_.abs_le.symm)

end Context

end Voronoi.RealAlgebra
