import Voronoi.Arbitrary.Triple

/-!
# Parameterized local inversion with a test on line derivatives
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

abbrev Z := ℝ × ℝ × ℝ

theorem pair_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {u : E} {v : F}
    (h : HasDerivAt f u t) (k : HasDerivAt g v t) :
    HasDerivAt (fun a => (f a,g a)) (u,v) t := by
  convert (h.hasFDerivAt.prodMk k.hasFDerivAt).hasDerivAt using 1
  simp

/-- A rank test with the parameters fixed. -/
def Full (g : R3 → Z) (x : R3) := ∀ (f : ℝ → R3) (v : R3), f 0 = x →
  HasDerivAt f v 0 → HasDerivAt (fun t => g (f t)) 0 0 → v = 0

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
variable {F : A → R3 → Z} {c : A}

theorem box_inverse (reg : Full (F c) x)
    (cd : ContDiffAt ℝ 1 (fun z : A × R3 => F z.1 z.2) (c,x)) :
    ∃ G : A → Z → R3, G c (F c x) = x ∧
      (∀ᶠ z : A × Z in 𝓝 (c,F c x), F z.1 (G z.1 z.2) = z.2 ∧
        ContinuousAt (fun w : A × Z => G w.1 w.2) z) ∧
      ∀ᶠ z : A × R3 in 𝓝 (c,x), G z.1 (F z.1 z.2) = z.2 := by
  let f (z : A × R3) := F z.1 z.2
  let B := fderiv ℝ f (c,x)
  let D := (ContinuousLinearMap.fst ℝ A R3).prod B
  have d : HasStrictFDerivAt f B (c,x) := cd.hasStrictFDerivAt one_ne_zero
  have ker : D.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨u,v⟩ h
    change (u,B (u,v)) = ((0,0) : A × Z) at h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    let l (t : ℝ) := x + t • v
    have a : l 0 = x := by simp [l]
    have b : HasDerivAt l v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have var := pair_deriv (hasDerivAt_const (0:ℝ) c) b
    have df : HasFDerivAt f B (c,l 0) := by rw [a]; exact d.hasFDerivAt
    have out := df.comp_hasDerivAt (f:=fun t => (c,l t)) 0 var
    rw [e] at out
    rw [reg l v a b out]
    rfl
  have rank : Module.finrank ℝ (A × R3) = Module.finrank ℝ (A × Z) := by
    simp [Module.finrank_prod,Z]
  let i := ContinuousLinearEquiv.ofBijective D ker
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rank).mp ker)
  let box (z : A × R3) := (z.1,f z)
  have w : HasStrictFDerivAt box (i : A × R3 →L[ℝ] A × Z) (c,x) :=
    (ContinuousLinearMap.fst ℝ A R3).hasStrictFDerivAt.prodMk d
  let e := w.toOpenPartialHomeomorph box
  have src : (c,x) ∈ e.source := w.mem_toOpenPartialHomeomorph_source
  refine ⟨fun p y => (e.symm (p,y)).2,congrArg Prod.snd (e.left_inv src),?_,?_⟩
  · have tg : (c,F c x) ∈ e.target := e.map_source src
    filter_upwards [e.open_target.mem_nhds tg] with z hz
    have h : ((e.symm z).1,F (e.symm z).1 (e.symm z).2) = z := e.right_inv hz
    have eq : (e.symm z).1 = z.1 := congrArg Prod.fst h
    have b : F (e.symm z).1 (e.symm z).2 = z.2 := congrArg Prod.snd h
    rw [eq] at b
    exact ⟨b,(e.continuousAt_symm hz).snd⟩
  · filter_upwards [e.open_source.mem_nhds src] with z hz
    exact congrArg Prod.snd (e.left_inv hz)

theorem Full.local_inj {g : R3 → Z} (reg : Full g x) (cd : ContDiffAt ℝ 1 g x) :
    ∀ᶠ y in 𝓝 x, g y = g x → y = x := by
  obtain ⟨G,eq,_,bk⟩ := box_inverse (A:=ℝ) (F:=fun _ => g) (c:=0) reg
    (cd.comp (f:=Prod.snd) (0,x) contDiffAt_snd)
  have c : ContinuousAt (fun y : R3 => ((0:ℝ),y)) x := by fun_prop
  filter_upwards [c.eventually bk] with y h
  change G 0 (g y) = y at h
  exact fun e => h.symm.trans ((congrArg (G 0) e).trans eq)

end Voronoi.Arbitrary
