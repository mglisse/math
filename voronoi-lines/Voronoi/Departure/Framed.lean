import Voronoi.Departure.Convert

/-!
# Counting a group that uses one horizontal direction box
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

open Exponent.Count

theorem framed [LinearOrder ι] (I : Bands C l₀ z₀) (R : Route V Z) {M : R.Label → Site R3}
    (D : Directions (V.image R.label) M) (same : ∀ i, L i = M (R.label i))
    (ok : ∀ e ∈ E, R.join e.1 e.2)
    (base : ∀ i ∈ V, (L i).foot (Z i) = Z i) (size : V.card ≤ m)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, Z e.1 ≠ Z e.2)
    (t : Fin (k+1) ↪o Fin n) (big : frameSize ≤ k)
    (obs : ∀ e ∈ E, ∀ u, Encoded (R.others e.1 e.2) L Z f e.1 e.2 C.ε (l₀ (t u)) (z₀ (t u))) :
    E.card ≤ frameCost m * V.card := by
  let G (x y : ι) := (x,y) ∈ E ∨ (y,x) ∈ E
  let U := V.filter (fun x => ∃ y, G x y)
  let S := fun i => (L i).face f.e
  have sm : U ⊆ V := filter_subset _ _
  have sub : E ⊆ U ×ˢ U := by
    rintro ⟨x,y⟩ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (ends h)).1,y,.inl h⟩,
      mem_filter.mpr ⟨(mem_product.mp (ends h)).2,x,.inr h⟩⟩
  have see ⦃a b⦄ (e : G a b) (u) : Encoded (R.others a b) S Z f a b C.ε (l₀ (t u)) (z₀ (t u)) := by
    have d : Encoded (R.others a b) L Z f a b C.ε (l₀ (t u)) (z₀ (t u)) :=
      e.elim (fun h => obs _ h u) (fun h => by
        have d := (obs (b,a) h u).flip
        rw [show (b,a).1 = b from rfl,show (b,a).2 = a from rfl,R.flip_others] at d
        exact d)
    exact d.face (fun i => (L i).face_same _)
  let l := l₀ ∘ tail t
  let z := z₀ ∘ tail t
  have old {a b} (e : G a b) (u : Fin k) : |inner ℝ (S a).u f.N| ≤ C.ε*(l u/32) :=
    (see e 0).tilt.trans (I.first (first_tail t u))
  have pick (u : Fin k) (a b) (e : G a b) :
      ∃ X Q, Look (R.others a b) S Z f.N a b C.ε X Q ∧ Polar.slope f.N (X-Q) ∈ Set.Icc (l u) (z u) ∧
        ‖Polar.ray f.N (X-Q)-f.T‖ < C.ε := see e u.succ
  choose! X Q H using pick
  let B : Book ι k := ⟨U,S,Z,f,fun u => l u/32,fun u => C.D*z u,X,
    fun u i j => width C f.N (X u i j) (Q u i j),R.sub sm,accuracy,fun _ => 1⟩
  have g : B.Valid := by
    have tilt (u : Fin k) ⦃a⦄ (ha : a ∈ U) :
        |inner ℝ (S a).u f.N| ≤ accuracy*(l u/32) := by
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      have pos : 0 < l u := I.pos _
      exact (old e u).trans (mul_le_mul_of_nonneg_right C.le (by positivity))
    refine ⟨(I.sub (tail t)).spans,fun _ => I.high _,?_,?_,?_,accurate,le_rfl,?_,tilt,
      (I.sub (tail t)).room,steady 1,?_,fun _ => .inl rfl⟩
    · intro i mi
      exact (((L i).face_same _).foot _).trans (base i (sm mi))
    · intro i j e
      change R.label i = R.label j at e
      change (L i).face f.e = (L j).face f.e
      rw [same i,same j,e]
    · intro i j mi mj e
      change ((L i).face f.e).u ≠ ((L j).face f.e).u
      rw [same i,same j]
      exact D.faces f (mem_image_of_mem _ (sm mi)) (mem_image_of_mem _ (sm mj)) e
    · intro a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      have pos : 0 < k := by unfold frameSize at big; omega
      let u : Fin k := ⟨0,pos⟩
      exact (see e u.succ).axis ((L a).face_pos _) (old e u)
    · intro u s hs
      refine ⟨le_rfl,by change accuracy * 1 ≤ accuracy; rw [mul_one],?_⟩
      intro a ha
      change |inner ℝ (S a).u f.N| * 1 ≤ _
      rw [mul_one]
      exact (tilt u ha).trans (mul_le_mul_of_nonneg_left hs.1 accurate.le)
  have test : ∀ e ∈ E, B.Edge e.1 e.2 := by
    rintro ⟨a,b⟩ e
    obtain ⟨ma,mb⟩ := mem_product.mp (sub e)
    refine ⟨ma,mb,dist_pos.mpr (diff _ e),ok _ e,?_⟩
    intro u
    obtain ⟨p,h,c⟩ := H u a b (.inl e)
    exact Look.visit (B:=B) (u:=u) (Q:=Q u a b) p c h rfl rfl (fun _ => rfl) rfl
      (fun _ m l r => mem_filter.mpr ⟨sm m,l,r⟩)
  exact (g.count big ((card_le_card sm).trans size) E test).trans
    (Nat.mul_le_mul_left _ (card_le_card sm))

end
end Voronoi.Departure
