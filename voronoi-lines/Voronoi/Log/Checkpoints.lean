import Voronoi.Log.Wall

/-!
# Five successive checkpoints give three candidate separating planes
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Wall

open Set Filter Split Exponent.Nearest LiftedSlice
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {F : α → α → Prop}
variable {U W : E} {l : ℕ}

theorem avoid (seed : Frame E) (A : Finset E) (nz : ∀ a ∈ A, a ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ a ∈ A, inner ℝ v a ≠ 0 := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨seed.N,norm_ne_zero_iff.mp (seed.normN.trans_ne one_ne_zero),
      by simp⟩
  | @insert a A _ ih =>
    obtain ⟨v,q,h⟩ := ih (fun z hz => nz _ (mem_insert_of_mem hz))
    by_cases b : inner ℝ v a = 0
    · have e : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ A, inner ℝ (v+t • a) z ≠ 0 := by
        refine A.eventually_all.mpr ?_
        intro z hz
        have c : Continuous (fun t : ℝ => inner ℝ (v+t • a) z) := by fun_prop
        exact (c.continuousAt (x:=0)).eventually (isOpen_ne.eventually_mem
          (by simpa only [zero_smul,add_zero] using h z hz))
      obtain ⟨t,g,p⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
      have u : inner ℝ (v+t • a) a ≠ 0 := by
        rw [inner_add_left,b,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq]
        exact mul_ne_zero (show 0 < t from p).ne'
          (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz _ (mem_insert_self _ _))))
      refine ⟨v+t • a,fun f => u (by rw [f,inner_zero_left]),?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact u
      · exact g z m
    · refine ⟨v,q,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact b
      · exact h z m

theorem separate (seed : Frame E) (V : Finset α) (P : Fin b → α → E)
    (diff : ∀ i x y, x ≠ y → P i x ≠ P i y) (B : Finset E) (bn : ∀ x ∈ B, x ≠ 0) :
    ∃ U, (∀ x ∈ B, inner ℝ x U ≠ 0) ∧
      ∀ ⦃x y⦄, x ∈ V → y ∈ V → x ≠ y → ∀ i, inner ℝ (P i x) U ≠ inner ℝ (P i y) U := by
  let T := (univ : Finset (Fin b)) ×ˢ ((V ×ˢ V).filter fun z => z.1 ≠ z.2)
  let d := fun z : Fin b × α × α => P z.1 z.2.1 - P z.1 z.2.2
  obtain ⟨U,_,p⟩ := avoid seed (B ∪ T.image d) (by
    intro x h
    rcases mem_union.mp h with m|m
    · exact bn x m
    obtain ⟨⟨i,x,y⟩,g,rfl⟩ := mem_image.mp m
    exact sub_ne_zero.mpr (diff _ _ _ (mem_filter.mp (mem_product.mp g).2).2))
  refine ⟨U,fun x h => by rw [real_inner_comm]; exact p _ (mem_union_left _ h),?_⟩
  intro x y hx hy ne i e
  have m : (i,x,y) ∈ T := mem_product.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩⟩
  exact p _ (mem_union_right _ (mem_image_of_mem d m))
    (by rw [real_inner_comm]; exact (inner_sub_left ..).trans (sub_eq_zero.mpr e))

theorem axis (seed : Frame E) (sk : Skew A) (V : Finset α) (s : α → Bool) (z : Fin 5 → ℝ) :
    ∃ U, (∀ i ∈ V, inner ℝ (A i).u U ≠ 0) ∧ ∀ ⦃x y⦄, x ∈ V → y ∈ V → x ≠ y → ∀ j,
      inner ℝ (vertex A s (z j) x) U ≠ inner ℝ (vertex A s (z j) y) U := by
  let B (i : α) := (A i).u
  obtain ⟨U,m,p⟩ := separate seed V (fun j => vertex A s (z j))
    (fun _ _ _ h => sk.disjoint _ _ h _ _) (V.image B) (by
      intro _ a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact norm_ne_zero_iff.mp ((A i).unit.trans_ne one_ne_zero))
  exact ⟨U,fun i h => m _ (mem_image_of_mem B h),p⟩

theorem transverse (seed : Frame E) (sk : Skew A) (V : Finset α) (U : E) (a : Fin 5 → ℝ) :
    ∃ W, ∀ ⦃x y⦄, x ∈ V → y ∈ V → x ≠ y → ∀ j,
      inner ℝ (place (A x) U (a j)) W ≠ inner ℝ (place (A y) U (a j)) W := by
  obtain ⟨W,_,p⟩ := separate seed V (fun j x => place (A x) U (a j))
    (fun _ _ _ h => sk.disjoint _ _ h _ _) ∅ (by simp)
  exact ⟨W,p⟩

def Covers (A : α → Site E) (s : α → Bool) (x y : α) (a b : ℝ) (M : Fin 3 → Wall E) :=
  ∀ X, side (s x) ((A x).station X) → side (s y) ((A y).station X) →
    ‖(A x).foot X‖^2 ∈ Set.Icc a b → ‖(A y).foot X‖^2 ∈ Set.Icc a b →
    ∃ k, (M k).Splits ((A x).foot X) ((A y).foot X)

theorem checkpoints [DecidableEq α] (seed : Frame E) (sk : Skew A)
    (s : α → Bool) (z : Fin 5 → ℝ) (size : V.card ≤ 2^h)
    (ends : ∀ ⦃x y⦄, F x y → x ∈ V ∧ y ∈ V ∧ x ≠ y)
    (test : ∀ (T : α → α → Prop) (i j : Fin 5) (_ : i < j) (M : Fin 3 → Wall E),
      (∀ ⦃x y⦄, T x y → F x y) →
      (∀ ⦃x y⦄, T x y → Covers A s x y (z i) (z j) M) → Sparse V T q l) :
    Sparse V F q ((2*h)^5*((2*h)^5*l)) := by
  obtain ⟨U,axis_ne,one⟩ := axis seed sk V s z
  have mem ⦃x y⦄ (e : F x y) : x ∈ V ∧ y ∈ V := ⟨(ends e).1,(ends e).2.1⟩
  refine Split.all (fun i x => inner ℝ (vertex A s (z i) x) U)
    size mem (fun _ _ g => one (ends g).1 (ends g).2.1 (ends g).2.2) ?_
  intro R r a sub cp
  obtain ⟨W,two⟩ := transverse seed sk V U a
  refine Split.all (fun i x => inner ℝ (place (A x) U (a i)) W) size
    (fun _ _ g => mem (sub g))
    (fun _ _ g => two (ends (sub g)).1 (ends (sub g)).2.1 (ends (sub g)).2.2) ?_
  intro T u c sub' ord
  obtain ⟨k,t,same⟩ := repeated (m:=1) (fun i => (r i,u i)) (by decide)
  let i := t 0
  let j := t 1
  have ij : i < j := t.strictMono (by decide)
  have e : (r j,u j) = (r i,u i) := (same 1).trans (same 0).symm
  obtain ⟨one,two⟩ := Prod.mk.inj e
  refine test T i j ij (options U W (r i) (u i) (a i) (a j) (c i) (c j))
    (fun _ _ g => sub (sub' g)) ?_
  intro x y g X sx sy bx by'
  obtain ⟨hx,hy⟩ := mem (sub (sub' g))
  have p := cp (sub' g) j
  have q := ord g j
  rw [one] at p
  rw [two] at q
  exact split (axis_ne _ hx) (axis_ne _ hy) (cp (sub' g) i) p
    (vertex_range U ⟨_,sx,rfl⟩ bx.1 bx.2) (vertex_range U ⟨_,sy,rfl⟩ by'.1 by'.2)
    (ord g i) q

end Wall

end Voronoi.Log
