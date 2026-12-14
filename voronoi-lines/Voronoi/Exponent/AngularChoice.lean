import Voronoi.Exponent.AngularPlane
import Voronoi.Exponent.Intervals

/-!
# Relabeling an angular comparison by direction at a central slope

Point is an ordinary pair witness on a finite set V of labels.
No real order on the labels is needed until a suitable work interval
has been chosen. At its central slope the direction statistic becomes
injective, so that the height and drawing lemmas apply.
-/

namespace Voronoi.Exponent.Angular

open Set Finset
open scoped Classical

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : α → α → Prop} {V : Finset α} {left : α → Prop}
variable {f : Frame E} {L : α → Site E}
variable {ε θ C K M δ σ : ℝ} {a b : α} {q : ℕ}

structure Point (f : Frame E) (V : Finset α) (L : α → Site E)
    (a b : α) (ε t r x : ℝ) : Prop where
  pos : 0 < r
  width : |x| ≤ ε*t
  off : ∀ i, i = a ∨ i = b → ‖(L i).p‖ ≤ ε*r*t
  tie : slice f (L b) r t x = slice f (L a) r t x
  strict : ∀ i ∈ V, i ≠ a → i ≠ b → slice f (L i) r t x < slice f (L a) r t x

def edge (F : α → α → Prop) (left : α → Prop) (V : Finset α) (a b : α) :=
  a ∈ V ∧ b ∈ V ∧ F a b ∧ left a

noncomputable def statistic (f : Frame E) (L : α → Site E) (θ : ℝ) (i : α) :=
  inner ℝ (L i).u (f.V θ 0)

structure Chosen (F : α → α → Prop) (left : α → Prop) (V : Finset α) (f : Frame E)
    (L : α → Site E) (θ C ε : ℝ) : Prop where
  pos : 0 < θ
  size : 4*θ ≤ 1
  orient : ∀ a b, edge F left V a b → statistic f L θ a ≤ statistic f L θ b
  near : ∀ i ∈ V, Small f (L i) ε θ
  transU : ∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc (θ/4) (4*θ), f.Stable ((L i).u-(L j).u) t
  transP : ∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc (θ/4) (4*θ), f.Stable ((L i).p-(L j).p) t
  selected : ∀ a b, edge F left V a b → ∃ R W : ℝ → ℝ,
    ContinuousOn R (Icc (θ/2) (2*θ)) ∧ ContinuousOn W (Icc (θ/2) (2*θ)) ∧
    ∀ t ∈ Icc (θ/2) (2*θ), Point f V L a b ε t (R t) (W t) ∧ Monomials.Within C (R t) (R θ)

namespace Chosen

variable (s : Chosen F left V f L θ C ε)
include s

theorem injective (pe : 0 < ε) (tiny : ε ≤ 1/1000)
    (directions : ∀ i j, i ≠ j → (L i).u ≠ (L j).u) :
    Set.InjOn (statistic f L θ) (V : Set α) := by
  intro i hi j hj eq
  by_contra ne
  have w : Window ε θ 0 :=
    ⟨pe.le,tiny,s.pos,by linarith only [s.size,s.pos],by rw [abs_zero]; exact (mul_pos pe s.pos).le⟩
  have mem : θ ∈ Icc (θ/4) (4*θ) := ⟨by linarith only [s.pos],by linarith only [s.pos]⟩
  apply distinct (s.near i hi) (s.near j hj) w (s.transU i hi j hj θ mem) (directions i j ne)
  rw [inner_sub_left,sub_eq_zero]
  exact eq

theorem select [Nonempty α] (simple : Layers.Simple F)
    (inj : Set.InjOn (statistic f L θ) (V : Set α)) :
    ∃ (S : ℝ → Site E) (R W : ℝ → ℝ → ℝ → ℝ),
      Selection f (labels F left V (statistic f L θ)) S R W θ C ε ∧
      ∀ i ∈ V, S (statistic f L θ i) = L i := by
  let p := statistic f L θ
  let g := Function.invFunOn p (V : Set α)
  let G := labels F left V p
  have back (i) (hi : i ∈ V) : g (p i) = i := inj.leftInvOn_invFunOn hi
  have fromLabel {a b} (e : G a b) : edge F left V (g a) (g b) := by
    obtain ⟨i,hi,j,hj,d,t,rfl,rfl⟩ := e
    rw [back i hi,back j hj]
    exact ⟨hi,hj,d,t⟩
  have act {a} (h : Active G a) : g a ∈ V ∧ p (g a) = a := by
    obtain ⟨b,e|e⟩ := h
    · obtain ⟨i,hi,j,_,_,_,rfl,rfl⟩ := e
      rw [back i hi]
      exact ⟨hi,rfl⟩
    · obtain ⟨i,_,j,hj,_,_,rfl,rfl⟩ := e
      rw [back j hj]
      exact ⟨hj,rfl⟩
  choose! R W cr cw h using fun a b (e : G a b) => s.selected _ _ (fromLabel e)
  refine ⟨L ∘ g,R,W,⟨s.pos,s.size,?_,?_,?_,?_,?_,cr,cw,?_⟩,
    fun i hi => congrArg L (back i hi)⟩
  · intro a b e
    obtain ⟨i,hi,j,hj,d,t,rfl,rfl⟩ := e
    exact (s.orient i j ⟨hi,hj,d,t⟩).lt_of_ne (fun eq => simple.2 _
      ((inj hi hj eq) ▸ d))
  · exact fun _ hi => s.near _ (act hi).1
  · exact fun _ _ hi hj _ => s.transU _ (act hi).1 _ (act hj).1
  · exact fun _ _ hi hj _ => s.transP _ (act hi).1 _ (act hj).1
  · intro i j hi hj lt
    rw [inner_sub_left,sub_pos]
    change p (g j) < p (g i)
    rwa [(act hi).2,(act hj).2]
  · intro a b e t ht
    obtain ⟨v,u⟩ := h a b e t ht
    refine ⟨v.pos,u.ge,u.le,v.width,?_,v.tie,?_⟩
    · exact fun i eq => v.off _ (eq.imp (congrArg g) (congrArg g))
    · intro i hi ne nf
      have neq (j) (hj : Active G j) (d : i ≠ j) : g i ≠ g j := by
        intro eq
        exact d ((act hi).2.symm.trans ((congrArg p eq).trans (act hj).2))
      exact v.strict _ (act hi).1 (neq _ (left_active e) ne) (neq _ (right_active e) nf)

omit s in
theorem ranks {p : α → ℝ} {S : ℝ → Site E}
    (rank : ∀ a b c d, edge F left V a b → edge F left V c d → ‖(L a).p‖ ≤ ‖(L d).p‖)
    (e : ∀ i ∈ V, S (p i) = L i) : HeightRank (labels F left V p) S := by
  rintro _ _ _ _ ⟨a,ma,b,mb,f,i,rfl,rfl⟩ ⟨c,mc,d,md,g,j,rfl,rfl⟩
  rw [e a ma,e d md]
  exact rank _ _ _ _ ⟨ma,mb,f,i⟩ ⟨mc,md,g,j⟩

theorem plane [Nonempty α] (simple : Layers.Simple F) (sides : Layers.Bipartite F left)
    (rank : ∀ a b c d, edge F left V a b → edge F left V c d → ‖(L a).p‖ ≤ ‖(L d).p‖)
    (tune : Tune C K M ε δ σ) (tiny : ε ≤ 1/1000)
    (directions : ∀ i j, i ≠ j → (L i).u ≠ (L j).u) :
    Nonempty (Plane.GraphImage F V ℂ) := by
  have inj := s.injective tune.pos tiny directions
  obtain ⟨_,_,_,sel,back⟩ := s.select simple inj
  obtain ⟨l,m,e⟩ := finite_stars (finite_base F left V (statistic f L θ))
  exact image simple sides inj (e.drawing (sel.tests tune (ranks rank back)))

end Chosen
end Voronoi.Exponent.Angular
