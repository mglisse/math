import Voronoi.Rate.Triple

/-!
# Sign tests from a polynomial number of specializations of a fixed list
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


namespace Tower

variable {D : Tower W} {G : Type 1} {b : G → ℕ} {P Q : G → W → Prop}

def determines (D : Tower W) (s : Finset (D.R A)) (p : I → A) (F : W → Prop) :=
  ∀ x y, (∀ i, D.same s (p i) x y) → (F x ↔ F y)

/-- One polynomial list with arbitrary coefficient parameters. Only the
number of parameter tuples inserted into the list grows with the input. -/
def uniform (D : Tower W) (b : G → ℕ) (P : G → W → Prop) :=
  ∃ (A : Type 1) (s : Finset (D.R A)) (k : ℕ),
  ∀ g, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → A),
    Fintype.card I ≤ (b g+2)^k ∧ D.determines s p (P g)

theorem basic (D : Tower W) (b : G → ℕ) (q : (D.ctx G).formula P) : D.uniform b P := by
  obtain ⟨s,h⟩ := q
  exact ⟨G,s,0,fun g => ⟨Unit,inferInstance,inferInstance,fun _ => g,by simp,
    fun x y h' => h g x y (h' ())⟩⟩

theorem scalar_pull {f : G → W → ℝ} (p : (D.ctx G).scalar f) (g : B → G) :
    (D.ctx B).scalar (fun b => f (g b)) := by
  obtain ⟨u,h⟩ := p
  exact ⟨D.sub g u,fun b w => (DFunLike.congr_fun (D.spec g b w) u).trans (h (g b) w)⟩

theorem list_all (D : Tower W) {ι : G → Type} (V : ∀ g, Finset (ι g))
    (size : ∀ g, (V g).card ≤ b g) (point : ∀ g, ι g)
    {F : ∀ g, ι g → W → Prop}
    (h : (D.ctx (Sigma ι)).formula (fun a w => F a.1 a.2 w)) :
    D.uniform b (fun g w => ∀ j ∈ V g, F g j w) := by
  obtain ⟨s,r⟩ := h
  refine ⟨Sigma ι,s,1,fun g => ?_⟩
  let I := Option ↥(V g)
  let p : I → Sigma ι := fun i => ⟨g,i.elim (point g) Subtype.val⟩
  refine ⟨I,inferInstance,inferInstance,p,?_,?_⟩
  · rw [show Fintype.card I = (V g).card+1 by simp [I],pow_one]
    have := size g
    omega
  · intro x y e
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    exact r ⟨g,j⟩ x y (e (some ⟨j,hj⟩))

namespace uniform

theorem congr (p : D.uniform b P) (h : ∀ g w, P g w ↔ Q g w) : D.uniform b Q :=
  (show P = Q from funext fun a => funext fun w => propext (h a w)) ▸ p

theorem merge (p : D.uniform b P) (q : D.uniform b Q) (f : Prop → Prop → Prop) :
    D.uniform b (fun g w => f (P g w) (Q g w)) := by
  obtain ⟨A,s,n,h⟩ := p
  obtain ⟨B,t,m,k⟩ := q
  refine ⟨A × B,D.pull Prod.fst s ∪ D.pull Prod.snd t,n+m,fun g => ?_⟩
  obtain ⟨I,_,_,a,c,z⟩ := h g
  obtain ⟨J,_,_,d,r,v⟩ := k g
  refine ⟨I × J,inferInstance,inferInstance,fun e => (a e.1,d e.2),?_,?_⟩
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul c r
  · intro x y e
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have l := z x y (fun u => (D.pull_iff (p:=(a u,d j)) Prod.fst s).mp
      (Agrees.left (e (u,j))))
    have r := v x y (fun u => (D.pull_iff (p:=(a i,d u)) Prod.snd t).mp
      (Agrees.right (e (i,u))))
    dsimp only
    rw [propext l,propext r]

theorem and (p : D.uniform b P) (q : D.uniform b Q) : D.uniform b (fun g w => P g w ∧ Q g w) :=
  p.merge q And

theorem imp (p : D.uniform b P) (q : D.uniform b Q) : D.uniform b (fun g w => P g w → Q g w) :=
  p.merge q (fun x y => x → y)

theorem not (p : D.uniform b P) : D.uniform b (fun g w => ¬ P g w) := by
  obtain ⟨A,s,k,h⟩ := p
  refine ⟨A,s,k,fun g => ?_⟩
  obtain ⟨I,_,_,a,c,z⟩ := h g
  exact ⟨I,inferInstance,inferInstance,a,c,fun x y e => (z x y e).not⟩

theorem exists_real {F : G → W × ℝ → Prop} (p : D.next.uniform b F) :
    D.uniform b (fun g w => ∃ x, F g (w,x)) := by
  obtain ⟨A,s,k,h⟩ := p
  refine ⟨A × A × A,D.basis s,k+(k+k),fun g => ?_⟩
  obtain ⟨I,_,_,a,c,r⟩ := h g
  refine ⟨I × I × I,inferInstance,inferInstance,data3 a,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
    exact Nat.mul_le_mul c (Nat.mul_le_mul c c)
  · have one (v w) (e : D.ready s a v w) : (∃ x, F g (v,x)) → ∃ x, F g (w,x) := by
      rintro ⟨x,u⟩
      obtain ⟨y,z⟩ := e.all x
      exact ⟨y,(r _ _ (fun i => Agrees.mono (z i) (enrich_contains s))).mp u⟩
    exact fun _ _ e => ⟨one _ _ e,one _ _ (ready.symm e)⟩

theorem forall_real {F : G → W × ℝ → Prop} (p : D.next.uniform b F) :
    D.uniform b (fun g w => ∀ x, F g (w,x)) := by
  exact p.not.exists_real.not.congr (by simp)

end uniform
end Tower

end Voronoi.Rate
