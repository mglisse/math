import Voronoi.Arbitrary.Maximal

/-!
# Uniform path bounds for triple curves and sections by spheres
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open RealAlgebra RealAlgebra.Context

def Sect (L : α → Site R3) (T : Finset α) (x : R3) (r : ℝ) :=
  {y | y ∈ ties L T ∧ dist y x = r}

def Taggable (d : ℕ) (W : Set R3) :=
  ∃ f : R3 → Fin d, ∀ x y, x ∈ W → y ∈ W → f x = f y → JoinedIn W x y

theorem Taggable.mono {W : Set R3} (h : Taggable m W) (l : m ≤ d) : Taggable d W := by
  obtain ⟨f,u⟩ := h
  exact ⟨fun x => Fin.castLE l (f x),fun x y a b e =>
    u x y a b (Fin.ext (congrArg (fun u : Fin d => u.val) e))⟩

theorem separate_formula {A R W : Type*} [CommRing R] {D : Context A W R}
    {X : A → W → R3} (p : D.vector X) (u : A → Single 3) :
    D.formula (fun a z => Separate (u a).L (u a).V (X a z)) := by
  let ι (a : A) := (u a).ι
  unfold Separate
  refine formula.bounded (ι:=ι) (fun a => (u a).V) (fun a => (u a).small)
    (fun a => (u a).i) ?_
  intro i
  refine formula.bounded (ι:=ι) (fun a => (u a).V) (fun a => (u a).small)
    (fun a => (u a).i) ?_
  intro j
  exact (D.fixed (fun a => i a ≠ j a)).imp
    ((p.foot (fun a => (u a).L (i a))).eq (p.foot (fun a => (u a).L (j a)))).not

theorem triple_formula {A R W : Type*} [CommRing R] {D : Context A W R}
    {X : A → W → R3} (p : D.vector X) (u : A → Single 3) :
    D.formula (fun a z => Triple (u a).L (u a).V (X a z)) := by
  refine ((D.fixed (fun a => (u a).V.card = 3)).and
    ((equal_formula p u).and (separate_formula p u))).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.card,h.equal,h.diff⟩⟩

theorem sect_formula {A R W : Type*} [CommRing R] {D : Context A W R}
    {X : A → W → R3} (p : D.vector X) (u : A → Single 3) (x : A → R3) (r : A → ℝ) :
    D.formula (fun a z => X a z ∈ Sect (u a).L (u a).V (x a) (r a)) := by
  have q := p.sub (D.vector_const x)
  refine ((equal_formula p u).and ((q.norm_le (D.scalar_const r)).and
    (q.le_norm (D.scalar_const r)))).congr ?_
  intro a w
  simp only [Sect,Set.mem_setOf_eq,dist_eq_norm,le_antisymm_iff]

structure Tags (d : ℕ) : Prop where
  plain : ∀ {α : Type} [Nonempty α] (L : α → Site R3) (T : Finset α), T.card ≤ 3 →
    Taggable d (ties L T)
  triple : ∀ {α : Type} [Nonempty α] (L : α → Site R3) (T : Finset α), T.card ≤ 3 →
    Taggable d {x | Triple L T x}
  sect : ∀ {α : Type} [Nonempty α] (L : α → Site R3) (T : Finset α), T.card ≤ 3 →
    ∀ x r, Taggable d (Sect L T x r)

theorem Tags.mono (h : Tags m) (l : m ≤ d) : Tags d :=
  ⟨fun L T n => (h.plain L T n).mono l,fun L T n => (h.triple L T n).mono l,
   fun L T n x r => (h.sect L T n x r).mono l⟩

theorem tags_exist : ∃ d : ℕ, 1 ≤ d ∧ Tags d := by
  obtain ⟨m,pm,g⟩ := tie_tags 3
  obtain ⟨n,_,h⟩ := space_bound (A:=Single 3) (P:=fun a x => Triple a.L a.V x)
    (triple_formula (xyz_poly (Single 3)) id)
  let A := Single 3 × R3 × ℝ
  obtain ⟨k,_,s⟩ := space_bound (A:=A) (P:=fun a x => x ∈ Sect a.1.L a.1.V a.2.1 a.2.2)
    (sect_formula (xyz_poly A) Prod.fst (fun a => a.2.1) (fun a => a.2.2))
  refine ⟨m+n+k,by omega,?_,?_,?_⟩
  · intro α _ L T nT
    obtain ⟨f,u⟩ := g L
    exact Taggable.mono (m:=m) ⟨f T,fun x y b _ => u T nT x y b⟩ (by omega)
  · intro α ne L T nT
    obtain ⟨a⟩ := ne
    obtain ⟨f,u⟩ := h ⟨α,T,nT,L,a,a⟩
    exact Taggable.mono (m:=n) ⟨f,fun x y b _ => u x y b⟩ (by omega)
  · intro α ne L T nT x r
    obtain ⟨a⟩ := ne
    obtain ⟨f,u⟩ := s (⟨α,T,nT,L,a,a⟩,x,r)
    exact Taggable.mono (m:=k) ⟨f,fun x y b _ => u x y b⟩ (by omega)

end Voronoi.Arbitrary
