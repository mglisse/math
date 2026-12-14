import Voronoi.Log.Crosscut
import Voronoi.Exponent.SliceGraph

/-!
# Paths from each vertex to their first boundary points
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

namespace Boundary

open scoped unitInterval
open Plane

variable {f g : I → ℂ} {a b c d : ℂ}

open Set

variable {S T : Set ℂ}

theorem first_level {Z : Type} [TopologicalSpace Z] {S : Set Z} {a b : Z} {g : Z → ℝ}
    (ct : Continuous g) (path : JoinedIn S a b) (hi : 0 ≤ g a) (lo : g b ≤ 0) :
    ∃ c ∈ S, g c = 0 ∧ JoinedIn {p ∈ S | 0 ≤ g p} a c := by
  let f := path.somePath.extend
  have start : f 0 = a := Path.extend_zero _
  have finish : f 1 = b := Path.extend_one _
  have has (t : ℝ) (ht : t ∈ I) : f t ∈ S := by
    change path.somePath.extend t ∈ S
    rw [Path.extend_apply _ ht]
    exact path.somePath_mem _
  let u := fun t => g (f t)
  have cont : Continuous u := ct.comp f.continuous
  have ini : 0 ≤ u 0 := by unfold u; rwa [start]
  have low : u 1 ≤ 0 := by unfold u; rwa [finish]
  obtain ⟨t,tm,h⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (u 1) (u 0) from ⟨low,ini⟩)
  let Z := I ∩ {x | u x = 0}
  have compact : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_eq cont continuous_const)
  obtain ⟨s,⟨hs,z⟩,bot⟩ := compact.exists_isLeast ⟨t,tm,h⟩
  have up : ∀ x ∈ Set.Icc 0 s, 0 ≤ u x := by
    intro x hx
    by_contra! h
    obtain ⟨v,hv,eq⟩ := intermediate_value_Icc' hx.1 cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc (u x) (u 0) from ⟨h.le,ini⟩)
    have le := bot (show v ∈ Z from ⟨⟨hv.1,hv.2.trans (hx.2.trans hs.2)⟩,eq⟩)
    have e := le_antisymm hx.2 (le.trans hv.2)
    exact h.ne (e.symm ▸ (show u s = 0 from z))
  refine ⟨f s,has s hs,z,JoinedIn.ofLine (f:=fun t => f (s*t))
    (f.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    (by simpa using start) (by simp) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have m : s*x ∈ Set.Icc (0:ℝ) s :=
    ⟨mul_nonneg hs.1 hx.1,mul_le_of_le_one_right hs.1 hx.2⟩
  exact ⟨has _ ⟨m.1,m.2.trans hs.2⟩,up _ m⟩

theorem first_zero (path : JoinedIn S a b) (hi : 0 ≤ a.im) (lo : b.im ≤ 0) :
    ∃ c ∈ S, c.im = 0 ∧ JoinedIn {p ∈ S | 0 ≤ p.im} a c :=
  first_level Complex.continuous_im path hi lo

theorem alternate (s : JoinedIn S a c) (t : JoinedIn T b d)
    (disj : Disjoint S T)
    (up : ∀ z ∈ S, 0 ≤ z.im) (vp : ∀ z ∈ T, 0 ≤ z.im)
    (ra : a.im = 0) (rb : b.im = 0) (rc : c.im = 0) (rd : d.im = 0)
    (ab : a.re < b.re) (bc : b.re < c.re) (cd : c.re < d.re) : False := by
  have miss : Miss s.somePath t.somePath :=
    ⟨s.somePath.continuous,t.somePath.continuous,fun i j eq =>
      Set.disjoint_left.mp disj (eq ▸ s.somePath_mem i) (t.somePath_mem j)⟩
  exact no_cross miss (fun i => up _ (s.somePath_mem i)) (fun i => vp _ (t.somePath_mem i))
    (by simpa using ra) (by simpa using rc) (by simpa using rb) (by simpa using rd)
    (by simpa using ab) (by simpa using bc) (by simpa using cd)

theorem nested {E : Finset α} (A : α → Set ℂ) (v : α → β) (z : α → ℝ)
    (start : β → ℂ)
    (runs : ∀ e ∈ E, 0 ≤ (start (v e)).im ∧
      ∃ b : ℂ, b.im ≤ 0 ∧ JoinedIn (A e) (start (v e)) b)
    (disj : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ A e, p ∈ A f → 0 ≤ p.im → v e = v f)
    (ord : ∀ e ∈ E, ∀ f ∈ E, z e < z f → ∀ a ∈ A e, ∀ b ∈ A f,
      a.im = 0 → b.im = 0 → a.re < b.re) :
    Cut.Nested v E z := by
  let U (x : β) := {p : ℂ | 0 ≤ p.im ∧ ∃ e ∈ E, v e = x ∧ p ∈ A e}
  have choose (e : α) (he : e ∈ E) :
      ∃ p ∈ A e, p.im = 0 ∧ JoinedIn (U (v e)) (start (v e)) p := by
    obtain ⟨hi,q,lo,hq⟩ := runs e he
    obtain ⟨p,hp,r,m⟩ := first_zero hq hi lo
    exact ⟨_,hp,r,m.mono (fun _ x => ⟨x.2,e,he,rfl,x.1⟩)⟩
  intro i j k l hi hj hk hl same other ij jk kl
  obtain ⟨a,ma,ra,pa⟩ := choose i hi
  obtain ⟨b,mb,rb,pb⟩ := choose j hj
  obtain ⟨c,mc,rc,pc⟩ := choose k hk
  obtain ⟨d,md,rd,pd⟩ := choose l hl
  rw [same] at pa
  rw [← other] at pd
  by_contra ne
  have sep : Disjoint (U (v k)) (U (v j)) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨up,e,he,eq,ep⟩ ⟨_,f,hf,r,fp⟩
    exact ne (r.symm.trans ((disj f hf e he p fp ep up).trans eq))
  exact alternate (pa.symm.trans pc) (pb.symm.trans pd) sep
    (fun _ h => h.1) (fun _ h => h.1) ra rb rc rd
    (ord i hi j hj ij _ ma _ mb ra rb) (ord j hj k hk jk _ mb _ mc rb rc)
    (ord k hk l hl kl _ mc _ md rc rd)

end Boundary

end Voronoi.Log
