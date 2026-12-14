import Voronoi.Rate.Formulas

/-!
# A polynomial number of codes for connected sign cells
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


theorem power_const (m : ℕ) {n : ℕ} (p : 2 ≤ n) : m ≤ n^m :=
  (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_left p _)

theorem shrink_code {X Y : Type*} [Fintype Y] (f : X → Y) (h : Fintype.card Y ≤ n) :
    ∃ t : X → Fin n, ∀ a b, t a = t b → f a = f b := by
  refine ⟨fun x => ((Fintype.equivFin Y) (f x)).castLE h,?_⟩
  intro a b e
  apply (Fintype.equivFin Y).injective
  exact Fin.ext (congrArg (fun i : Fin n => i.val) e)

namespace Tower

variable {D : Tower W}
variable {s : Finset (D.R A)[X]} {p : I → A} {v w : W} {i j : I}

/-- A path code bounds the number of path components for every Boolean
combination of all specializations of the prescribed list. -/
def Paths (D : Tower W) :=
  ∀ (A : Type 1) (s : Finset (D.R A)) (k : ℕ), ∃ l : ℕ,
    ∀ {I : Type} [Fintype I] [Nonempty I] {n : ℕ}, 2 ≤ n → Fintype.card I ≤ n^k →
    ∀ p : I → A, ∃ t : W → Fin (n^l), ∀ v w, t v = t w →
      JoinedIn {y | ∀ i, D.same s (p i) v y} v w

theorem axis_paths : axis.Paths := by
  intro A s k
  obtain ⟨m,_,tag,g⟩ := tags (enrich s)
  refine ⟨(k+k)+(m+m),?_⟩
  intro I _ _ n h c p
  let σ : I → (A → ℝ) →+* ℝ := fun i => Pi.evalRingHom _ (p i)
  choose i j u using tight_signs s σ
  let r (a : I) (x : ℝ) := tag (up (σ a) x)
  let f (x : ℝ) := ((i x,j x),(r (i x) x,r (j x) x))
  have b : Fintype.card ((I × I) × Fin m × Fin m) ≤ n^((k+k)+(m+m)) := by
    simp only [Fintype.card_prod,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul c c) (Nat.mul_le_mul (power_const _ h) (power_const _ h))
  obtain ⟨t,e⟩ := shrink_code f b
  refine ⟨t,?_⟩
  intro x y he
  obtain ⟨l,a⟩ := Prod.mk.inj (e x y he)
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj l
  obtain ⟨a₁,a₂⟩ := Prod.mk.inj a
  rw [← e₁] at a₁
  rw [← e₂] at a₂
  have v := u x y (g _ _ a₁) (g _ _ a₂)
  exact (joined x y).mono fun _ m k =>
    (convex_signs (enrich_closed _) (v k) m).mono (enrich_contains s)

theorem vertical (e : ∀ i, D.agreeAt s p v x v y i) :
    JoinedIn {z | ∀ i, D.next.same s (p i) (v,x) z} (v,x) (v,y) := by
  have j := (joined x y).map (f:=fun a => (v,a)) (continuous_const.prodMk continuous_id)
  refine j.mono ?_
  rintro _ ⟨z,m,rfl⟩ i
  exact (convex_signs (σ:=(D.ctx A).read (p i) v) (enrich_closed s) (e i) m).mono
    (enrich_contains _)

theorem lift_path [Fintype I] [Nonempty I]
    (j : JoinedIn {z | D.ready s p v z} v w) (e : ∀ i, D.agreeAt s p v x w y i) :
    JoinedIn {z | ∀ i, D.next.same s (p i) (v,x) z} (v,x) (w,y) := by
  let V := {z | D.ready s p v z}
  obtain ⟨Y,c,h⟩ := section_on (D:=D) (V:=V) (s:=s) (p:=p) (v:=v) (fun _ m => m) x
  have j' := j.map_continuousOn (continuousOn_id.prodMk c)
  have link : JoinedIn {z | ∀ i, D.next.same s (p i) (v,x) z} (v,Y v) (w,Y w) := by
    refine j'.mono ?_
    rintro _ ⟨z,m,rfl⟩ i
    exact Agrees.mono (h z m i) (enrich_contains _)
  have l := vertical (h v j.source_mem)
  have r := vertical (D:=D) (p:=p) (s:=s) (v:=w) (x:=y) (y:=Y w) fun i =>
    Agrees.trans (Agrees.symm (e i)) (h w j.target_mem i)
  exact (l.trans link).trans (r.symm.mono fun _ hz i =>
    Agrees.trans (Agrees.mono (e i) (enrich_contains s)) (hz i))

theorem Paths.next (h : D.Paths) : D.next.Paths := by
  intro A s k
  obtain ⟨l,u⟩ := h _ (D.basis s) (k+(k+k))
  obtain ⟨m,_,tag,g⟩ := tags (enrich s)
  refine ⟨l+((k+k)+(m+m)),?_⟩
  intro I _ _ n h c p
  have b : Fintype.card (I × I × I) ≤ n^(k+(k+k)) := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
    exact Nat.mul_le_mul c (Nat.mul_le_mul c c)
  obtain ⟨base,go⟩ := u h b (data3 p)
  choose i j active using fun w : W × ℝ => D.controlling s p w.1 w.2
  let r (a : I) (w : W × ℝ) := tag ((D.ctx A).next.read (p a) w)
  let f (w : W × ℝ) := (base w.1,(i w,j w),(r (i w) w,r (j w) w))
  have small : Fintype.card (Fin (n^l) × (I × I) × Fin m × Fin m) ≤ n^(l+((k+k)+(m+m))) := by
    simp only [Fintype.card_prod,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul c c)
      (Nat.mul_le_mul (power_const _ h) (power_const _ h)))
  obtain ⟨t,e⟩ := shrink_code f small
  refine ⟨t,?_⟩
  rintro ⟨v,x⟩ ⟨w,y⟩ he
  obtain ⟨z,l⟩ := Prod.mk.inj (e _ _ he)
  obtain ⟨d,a⟩ := Prod.mk.inj l
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj d
  obtain ⟨a₁,a₂⟩ := Prod.mk.inj a
  rw [← e₁] at a₁
  rw [← e₂] at a₂
  have path : JoinedIn {z | D.ready s p v z} v w := go v w z
  exact lift_path path ((active (v,x)).extend path.target_mem (g _ _ a₁) (g _ _ a₂))

theorem Paths.bound {G : Type 1} {b : G → ℕ} {P : G → W → Prop}
    (h : D.Paths) (f : D.uniform b P) :
    ∃ l : ℕ, ∀ g, ∃ t : W → Fin ((b g+2)^l), ∀ v w, P g v → t v = t w →
      JoinedIn {z | P g z} v w := by
  obtain ⟨A,s,k,y⟩ := f
  obtain ⟨l,z⟩ := h A s k
  refine ⟨l,fun g => ?_⟩
  obtain ⟨I,_,_,p,c,e⟩ := y g
  obtain ⟨tag,h⟩ := z (by omega) c p
  exact ⟨tag,fun v w u a => (h _ _ a).mono fun _ m => (e _ _ m).mp u⟩

end Tower

end Voronoi.Rate
