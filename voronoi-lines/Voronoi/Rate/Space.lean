import Voronoi.Rate.Balanced

/-!
# Vector conditions and scalar comparisons with a variable number of labels
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent

namespace Tower

variable {D : Tower W} {G : Type 1} {b : G → ℕ} {Y : G → W → R3}
variable {ι β : G → Type}

theorem vector_pull (h : (D.ctx G).vector Y) (f : A → G) :
    (D.ctx A).vector (fun a w => Y (f a) w) := by
  let k := Frame.euclidean
  have p (e : R3) := D.scalar_pull (h (fun _ => e)) f
  have z := point_poly (p k.N) (p k.T) (p k.e)
  have eq (a : A) (w : W) :
      point (inner ℝ (Y (f a) w) k.N) (inner ℝ (Y (f a) w) k.T)
        (inner ℝ (Y (f a) w) k.e) = Y (f a) w := (k.split _).symm
  simpa only [eq] using z

theorem uniform.exists_space {P : G → W → R3 → Prop}
    (p : D.next.next.next.uniform b (fun a w => P a w.1.1.1 (point w.1.1.2 w.1.2 w.2))) :
    D.uniform b (fun a w => ∃ X, P a w X) := by
  have holds : D.uniform b (fun a w => ∃ x y z, P a w (point x y z)) :=
    p.exists_real.exists_real.exists_real
  refine holds.congr ?_
  intro a w
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨_,h⟩
  · rintro ⟨X,h⟩
    obtain ⟨x,y,z,rfl⟩ := point_onto X
    exact ⟨_,_,_,h⟩

theorem uniform.space_bound {P : G → R3 → Prop}
    (h : axis.next.next.uniform b (fun a w => P a (xyz w))) :
    ∃ l : ℕ, ∀ a, ∃ tag : R3 → Fin ((b a+2)^l), ∀ x y, P a x → tag x = tag y →
      JoinedIn {z | P a z} x y := by
  let c (x : R3) := ((inner ℝ x Frame.euclidean.N,inner ℝ x Frame.euclidean.T),
    inner ℝ x Frame.euclidean.e)
  have eq (x) : xyz (c x) = x := (Frame.euclidean.split x).symm
  obtain ⟨l,f⟩ := axis_paths.next.next.bound h
  refine ⟨l,?_⟩
  intro a
  obtain ⟨k,g⟩ := f a
  refine ⟨k ∘ c,?_⟩
  intro x y hx e
  have z := (g (c x) (c y) (by rwa [eq]) e).map xyz_cont
  rw [eq,eq] at z
  exact z.mono fun _ ⟨w,hw,h⟩ => h ▸ hw

theorem strict (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ b a)
    (i j : ∀ a, ι a) (H : ∀ a, ι a → W → ℝ)
    (h : (D.ctx (Sigma ι)).scalar (fun g w => H g.1 g.2 w))
    (p : (D.ctx G).scalar (fun a w => H a (i a) w)) :
    D.uniform b (fun a w => ∀ k ∈ V a, k ≠ i a → k ≠ j a → H a k w < H a (i a) w) := by
  refine D.list_all V small i (F:=fun a k w => k ≠ i a → k ≠ j a → H a k w < H a (i a) w) ?_
  exact ((D.ctx _).fixed (fun g => g.2 ≠ i g.1)).imp
    (((D.ctx _).fixed (fun g => g.2 ≠ j g.1)).imp (h.lt (D.scalar_pull p Sigma.fst)))

theorem unique [∀ a, Fintype (ι a)] (small : ∀ a, Fintype.card (ι a) ≤ b a)
    (i : ∀ a, ι a) (H : ∀ a, ι a → W → ℝ)
    (h : (D.ctx (Sigma ι)).scalar (fun g w => H g.1 g.2 w))
    (p : (D.ctx G).scalar (fun a w => H a (i a) w)) :
    D.uniform b (fun a w => ∀ k, i a ≠ k → H a k w < H a (i a) w) := by
  have r := D.list_all (fun a : G => (univ : Finset (ι a))) (b:=b)
    (fun a => (card_univ.trans_le (small a))) i (F:=fun a k w => i a ≠ k → H a k w < H a (i a) w)
    (((D.ctx _).fixed (fun g => i g.1 ≠ g.2)).imp (h.lt (D.scalar_pull p Sigma.fst)))
  simpa only [Finset.mem_univ,forall_const] using r

end Tower

end Voronoi.Rate
