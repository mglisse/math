import Voronoi.Rate.Definable

/-!
# Simultaneous control of the coordinates of a choice
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent

variable {β : Type} {G : Type 1} {b : G → ℕ} {D : Tower W}
variable {P : G → ℝ → R3 → Prop} {O : G → β → R3 → R3} {δ : G → ℝ}
variable {X Y : G → W → R3} {t u : G → W → ℝ} {K p : ℝ}

namespace Forward

def Away (b : G → ℕ) (Q : G → ℝ → ℝ → ℝ → Prop) :=
  ∃ k l : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ g, ∃ C : Finset ℝ, C.card ≤ (b g+2)^l ∧
    ∀ u v, 0 < u → Safe C (p^k) u v → Q g p u v

theorem Away.all [Fintype I] {Q : G → ℝ → ℝ → ℝ → I → Prop}
    (h : ∀ i, Away b (fun g p u v => Q g p u v i)) :
    Away b (fun g p u v => ∀ i, Q g p u v i) := by
  unfold Away at h
  choose k l d using h
  refine ⟨univ.sup k,Fintype.card I+univ.sup l,fun p pp g => ?_⟩
  choose C c w using fun i => d i p pp g
  obtain ⟨D,m,r⟩ := merge_cuts univ C k
  refine ⟨D,m.trans ?_,fun u v pu safe i =>
    w i u v pu (r p (by linarith) _ _ safe i (mem_univ i))⟩
  have t := Finset.sum_le_sum (s:=univ) (g:=fun _ => (b g+2)^(univ.sup l)) fun i hi =>
    (c i).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup hi))
  rw [sum_const,card_univ,smul_eq_mul] at t
  rw [pow_add]
  exact t.trans (Nat.mul_le_mul_right _ (power_const _ (by omega)))

noncomputable def axis : Fin 3 → R3 := ![f.N,f.T,f.e]

theorem norm_axis (i) : ‖axis i‖ = 1 := by
  fin_cases i
  · exact f.normN
  · exact f.normT
  · exact f.norme

def Coordinate (P : ℝ → R3 → Prop) (O : β → R3 → R3) (i : β × Fin 3) (t y : ℝ) :=
  ∃ X, P t X ∧ inner ℝ (O i.1 X) (axis i.2) = y

theorem Family.coordinate (h : Family b P) (o : Outputs O) (i : β × Fin 3) :
    Tower.axis.next.uniform b (fun a w => Coordinate (P a) (O a) i w.1 w.2) := by
  unfold Coordinate
  apply Tower.uniform.exists_space
  have x := (line G).next.last_space
  let D := Tower.axis.next.next.next.next
  refine (h D (scalar_line G).lift.lift.lift.lift x).and (D.basic _ ?_)
  exact ((o D x i.1) (fun _ => axis i.2)).eq (line G).last.lift.lift.lift

theorem Family.controls (h : Family b P) (o : Outputs O) (kn : 1 ≤ K)
    (bound : ∀ g t X, P g t X → ∀ i, ‖O g i X‖ ≤ K)
    (single : ∀ g t X Y, P g t X → P g t Y → X = Y) (i : β × Fin 3) :
    Away b (fun g p u v => ∀ x ∈ Icc u v, ∀ r, Coordinate (P g) (O g) i x r →
      ∀ y ∈ Icc u v, ∃ z, Coordinate (P g) (O g) i y z ∧ |r-z| < 1 / p) := by
  apply Tower.uniform.slow (F:=fun a => Coordinate (P a) (O a) i) (h.coordinate o i) kn
  · rintro a t _ ⟨X,p,rfl⟩
    exact (abs_real_inner_le_norm _ _).trans (by rw [norm_axis,mul_one]; exact bound a t X p _)
  · rintro a t _ _ ⟨X,p,rfl⟩ ⟨Y,q,rfl⟩
    rw [single a t X Y p q]

theorem Family.motion [Fintype β] [Nonempty β] (h : Family b P) (o : Outputs O) (kn : 1 ≤ K)
    (bound : ∀ g t X, P g t X → ∀ i, ‖O g i X‖ ≤ K)
    (single : ∀ g t X Y, P g t X → P g t Y → X = Y) :
    Away b (fun g p => Moves (P g) (O g) (3/p)) := by
  obtain ⟨k,l,w⟩ := Away.all (h.controls o kn bound single)
  refine ⟨k,l,fun p pp g => ?_⟩
  obtain ⟨C,c,d⟩ := w p pp g
  refine ⟨C,c,?_⟩
  intro u v pu safe x hx X hit y hy
  have all (i : β × Fin 3) := d _ _ pu safe i x hx _ ⟨X,hit,rfl⟩ y hy
  obtain ⟨_,⟨Y,good,_⟩,_⟩ := all (Classical.arbitrary _)
  have size (i : β) (j : Fin 3) : |inner ℝ (O g i X-O g i Y) (axis j)| < 1/p := by
    obtain ⟨_,⟨Z,hz,rfl⟩,s⟩ := all (i,j)
    rw [inner_sub_left,single _ _ _ _ good hz]
    exact s
  refine ⟨Y,good,fun i => (f.norm_bound _).trans ?_⟩
  exact (add_le_add (add_le_add (size i 0).le (size i 1).le) (size i 2).le).trans
    (le_of_eq (by ring))

/-- The excluded factor depends polynomially on reciprocal tolerance. For
all positive times in an allowed window, every witness can be continued
to every later time in that window, up to the prescribed output error. -/
theorem Family.forward [Fintype β] [Nonempty β] (h : Family b P) (o : Outputs O)
    (kn : 1 ≤ K) (δ : G → ℝ)
    (cont : ∀ g i, Continuous (O g i))
    (bnd : ∀ g t, Bornology.IsBounded {X | P g t X})
    (bound : ∀ g t X, P g t X → ∀ i, ‖O g i X‖ ≤ K) :
    ∃ k l : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ g, 9/p ≤ δ g →
      ∃ C : Finset ℝ, C.card ≤ (b g+2)^l ∧ ∀ u v, 0 < u → Safe C (p^k) u (2*v) →
        Transfers (P g) (O g) (δ g) u v := by
  obtain ⟨k,l,w⟩ := (h.pick o δ).motion o kn
    (fun g t _ pick => picked_bound (cont g) (bound g t) pick)
    (fun _ _ _ _ a b => First.unique a b)
  refine ⟨k,l,fun p pp g le => ?_⟩
  obtain ⟨C,c,d⟩ := w p pp g
  exact ⟨C,c,fun _ _ pu safe => transfer (cont g) (bnd g)
    pu (by linarith) le (d _ _ pu safe)⟩

end Forward


end Voronoi.Rate
