import Voronoi.Exponent.AngularGraph
import Voronoi.Exponent.Bipartite
import Voronoi.Exponent.PlaneModel

/-!
# Angular graph exclusion by the square-root argument

The scalar ordering may change with the chosen small induced graph.
Right-side vertices of degree one are allowed. The drawing chooses
a vacant interval next to their unique neighbor.
-/

namespace Voronoi.Exponent.Angular

open Layers
open scoped unitInterval Classical

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : ι → ι → Prop} {V : Finset ι} {left : ι → Prop} {p : ι → ℝ}
variable {B : ℝ → ℝ × ℝ} {a b : ι} {q : ℕ}

def labels (F : ι → ι → Prop) (left : ι → Prop) (V : Finset ι)
    (p : ι → ℝ) (x y : ℝ) : Prop :=
  ∃ i ∈ V, ∃ j ∈ V, F i j ∧ left i ∧ p i = x ∧ p j = y

theorem finite_base (F : ι → ι → Prop) (left : ι → Prop) (V : Finset ι) (p : ι → ℝ) :
    {x | ∃ y, labels F left V p x y}.Finite := by
  refine (V.finite_toSet.image p).subset ?_
  rintro x ⟨_,i,hi,_,_,_,_,eq,_⟩
  exact ⟨i,hi,eq⟩

noncomputable def place (p : ι → ℝ) (B : ℝ → ℝ × ℝ) (left : ι → Prop) (x : ι) :=
  if left x then (p x,0) else B (p x)

def arc (p : ι → ℝ) (B : ℝ → ℝ × ℝ) (left : ι → Prop) (x y : ι) : Set (ℝ × ℝ) :=
  {z | ∃ i j, ((i = x ∧ j = y) ∨ (i = y ∧ j = x)) ∧ left i ∧
    ∃ t ∈ I, segment B (p i) (p j) t = z}

theorem arc_symm (p : ι → ℝ) (B : ℝ → ℝ × ℝ) (left : ι → Prop) (a b : ι) :
    arc p B left a b = arc p B left b a := by
  ext z
  exact ⟨fun ⟨i,j,e,h,v⟩ => ⟨i,j,e.symm,h,v⟩,fun ⟨i,j,e,h,v⟩ => ⟨i,j,e.symm,h,v⟩⟩

theorem ordered_path (p : ι → ℝ) (B : ℝ → ℝ × ℝ) (ha : left a) (hb : ¬ left b) :
    JoinedIn (arc p B left a b) (place p B left a) (place p B left b) := by
  refine JoinedIn.ofLine (f:=segment B (p a) (p b)) ?_ ?_ ?_ ?_
  · unfold segment
    fun_prop
  · simp [place,ha,segment]
  · simp [place,hb,segment]
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨a,b,.inl ⟨rfl,rfl⟩,ha,t,ht,rfl⟩

theorem image (simple : Simple F) (sides : Bipartite F left)
    (inj : Set.InjOn p (V : Set ι)) (d : Drawing (labels F left V p) B) :
    Nonempty (Plane.GraphImage F V ℂ) := by
  have lab {x y i j : ι} (hx : x ∈ V) (hy : y ∈ V) (g : F x y)
      (e : (i = x ∧ j = y) ∨ (i = y ∧ j = x)) (h : left i) :
      i ∈ V ∧ j ∈ V ∧ labels F left V p (p i) (p j) := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy,_,hx,_,hy,g,h,rfl,rfl⟩
    · exact ⟨hy,hx,_,hy,_,hx,simple.1 g,h,rfl,rfl⟩
  have net : Nonempty (Plane.GraphImage F V (ℝ × ℝ)) := by
    refine ⟨place p B left,arc p B left,?_,?_⟩
    · intro a _ b _ g
      by_cases h : left a
      · exact ordered_path p B h ((sides g).mp h)
      · rw [arc_symm]
        exact (ordered_path p B ((sides (simple.1 g)).mpr h) h).symm
    · intro a ha b hb g c hc e he ge ac ae bc be
      apply Set.disjoint_left.mpr
      rintro _ ⟨i,j,f,l,t,ht,rfl⟩ ⟨k,m,h,z,u,hu,eq⟩
      obtain ⟨hi,hj,r⟩ := lab ha hb g f l
      obtain ⟨hk,hm,w⟩ := lab hc he ge h z
      have ne : i ≠ k ∧ j ≠ m := by
        rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
      rcases d.2 _ _ _ _ t u r w ht hu eq.symm with ⟨_,_,a⟩|⟨_,_,b⟩|⟨a,_,_⟩
      · exact ne.1 (inj hi hk a)
      · exact ne.2 (inj hj hm b)
      · exact ne.1 (inj hi hk a)
  obtain ⟨s⟩ := net
  exact ⟨s.project _ Complex.equivRealProdCLM.symm.continuous.continuousOn
    Complex.equivRealProdCLM.symm.injective.injOn⟩

theorem test_exclusion [DecidableEq ι] (simple : Simple F) (sides : Bipartite F left)
    (tests : ∀ S ⊆ V, S.card ≤ 9*q+6 →
      ∃ (p : ι → ℝ) (r : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (K w : ℝ),
        Set.InjOn p (S : Set ι) ∧ HeightTests (labels F left S p) r H K w) :
    ¬ Model F V q := by
  apply Plane.GraphImage.excluded simple
  intro S sub size
  obtain ⟨p,r,H,K,w,inj,g⟩ := tests S sub size
  obtain ⟨l,m,e⟩ := finite_stars (finite_base F left S p)
  exact image simple sides inj (e.drawing g)

theorem angular_exclusion [DecidableEq ι] (simple : Simple F) (sides : Bipartite F left)
    {C : ℝ} (one : 1 ≤ C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    (∀ S ⊆ V, S.card ≤ 9*q+6 →
      ∃ (p : ι → ℝ) (f : Frame E) (L : ℝ → Site E) (R W : ℝ → ℝ → ℝ → ℝ) (θ : ℝ),
        Set.InjOn p (S : Set ι) ∧ Selection f (labels F left S p) L R W θ C ε ∧
          HeightRank (labels F left S p) L) →
    ¬ Model F V q := by
  obtain ⟨_,_,_,_,e,pe,h⟩ := tune C one
  refine ⟨e,pe,fun ε pos small sel => test_exclusion simple sides ?_⟩
  intro S sub size
  obtain ⟨p,f,L,R,W,θ,inj,g,rank⟩ := sel S sub size
  exact ⟨p,_,_,_,_,inj,g.tests (h ε pos small) rank⟩

end Voronoi.Exponent.Angular
