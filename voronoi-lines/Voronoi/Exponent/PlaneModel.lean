import Voronoi.Exponent.PlaneObstruction
import Voronoi.Exponent.AlternatingModel

/-!
# Passing from a small minor model to a plane obstruction

A weak drawing uses arbitrary continuous paths as edges. It need
only separate independent edges. The image of each root set with
one matching edge added contains a path from the root to a fixed
endpoint. These paths would give a forbidden three by three network.
-/

namespace Voronoi.Exponent.Plane

open Finset Layers
open scoped unitInterval Classical

variable {α E : Type*} [TopologicalSpace E] {G : α → α → Prop}
variable {S T V : Finset α} {M : Finset (α × α)} {a b : α} {q : ℕ}

structure GraphImage (G : α → α → Prop) (V : Finset α) (E : Type*) [TopologicalSpace E] where
  place : α → E
  arc : α → α → Set E
  path : ∀ a ∈ V, ∀ b ∈ V, G a b → JoinedIn (arc a b) (place a) (place b)
  apart : ∀ a ∈ V, ∀ b ∈ V, G a b → ∀ c ∈ V, ∀ d ∈ V, G c d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → Disjoint (arc a b) (arc c d)

namespace GraphImage

variable (s : GraphImage G V E)

def drawn (S : Finset α) := {y | ∃ a ∈ S, ∃ b ∈ S, G a b ∧ y ∈ s.arc a b}

theorem connect (sub : S ⊆ V) (r : Rooted G a S) (mem : b ∈ S) (ne : b ≠ a) :
    JoinedIn (s.drawn S) (s.place a) (s.place b) := by
  let P (v : α) := v = a ∨ JoinedIn (s.drawn S) (s.place a) (s.place v)
  have step (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) (g : G x y) (prev : P x) : P y := by
    have link : JoinedIn (s.drawn S) (s.place x) (s.place y) :=
      (s.path x (sub hx) y (sub hy) g).mono (fun _ hz => ⟨x,hx,y,hy,g,hz⟩)
    exact .inr (prev.elim (fun eq => eq ▸ link) (fun h => h.trans link))
  exact (r.reach P (.inl rfl) step b mem).resolve_left ne

theorem separate (left : S ⊆ V) (right : T ⊆ V) (disj : Disjoint S T) :
    Disjoint (s.drawn S) (s.drawn T) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨a,ha,b,hb,g,t⟩ ⟨c,hc,d,hd,e,u⟩
  have ne {i j : α} (x : i ∈ S) (z : j ∈ T) : i ≠ j :=
    fun eq => disjoint_left.mp disj x (eq.symm ▸ z)
  exact Set.disjoint_left.mp (s.apart a (left ha) b (left hb) g c (right hc) d (right hd) e
    (ne ha hc) (ne ha hd) (ne hb hc) (ne hb hd)) t u

noncomputable def project (f : E → ℂ) (cont : ContinuousOn f (s.drawn V))
    (inj : Set.InjOn f (s.drawn V)) : GraphImage G V ℂ where
  place i := f (s.place i)
  arc i j := f '' s.arc i j
  path i hi j hj e := (s.path i hi j hj e).map_continuousOn (cont.mono
    (fun _ hx => ⟨i,hi,j,hj,e,hx⟩))
  apart := by
    intro i hi j hj e k hk l hl g a b c d
    apply Set.disjoint_left.mpr
    rintro y ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    have h := inj ⟨k,hk,l,hl,g,hw⟩ ⟨i,hi,j,hj,e,hz⟩ eq
    exact Set.disjoint_left.mp (s.apart _ hi _ hj e _ hk _ hl g a b c d) hz (h ▸ hw)

variable [DecidableEq α]

theorem obstruction (d : GraphImage G V ℂ) (simple : Simple G)
    (m : Matching G V M) (three : M.card = 3)
    (A : Three → Finset α) (sub : ∀ i, A i ⊆ V)
    (branches : ∀ i, Branch G M (A i) q)
    (apart : ∀ i k, i ≠ k → Disjoint (A i) (A k)) : False := by
  let e := (Fintype.equivFinOfCardEq (α:=↥M) (n:=3) (by simpa using three)).symm
  let f (j : Three) := (e j).val
  have edge (j : Three) : f j ∈ M := (e j).property
  have inc (j : Three) : ends (f j) ⊆ used M := ends_used (edge _)
  let W (i j : Three) := ends (f j) ∪ A i
  have inside (i j : Three) : W i j ⊆ V := union_subset ((inc j).trans m.used_sub) (sub i)
  have split (i k j l : Three) (ik : i ≠ k) (jl : j ≠ l) : Disjoint (W i j) (W k l) := by
    have ne : f j ≠ f l := fun eq => jl (e.injective (Subtype.ext eq))
    unfold W
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨m.disj _ (edge j) _ (edge l) ne,((branches k).fresh.mono_right (inc j)).symm⟩,
      (branches i).fresh.mono_right (inc l),apart i k ik⟩
  choose r root using fun i => (branches i).connected
  have path (i j : Three) :
      JoinedIn (d.drawn (W i j)) (d.place (r i)) (d.place (f j).1) := by
    have start := (branches i).attach simple m (root i) (edge j)
    have a : (f j).1 ∈ ends (f j) := by simp [ends]
    have ne : (f j).1 ≠ r i := fun eq =>
      disjoint_left.mp (branches i).fresh (root i).root (eq ▸ inc j a)
    exact d.connect (inside i j) start (mem_union_left _ a) ne
  let p (i j : Three) (t : I) := (path i j).somePath t
  have net : Network (fun i => d.place (r i)) (fun j => d.place (f j).1) p := by
    refine ⟨fun i j => (path i j).somePath.source,fun i j => (path i j).somePath.target,?_⟩
    intro i k j l ik jl
    refine ⟨(path i j).somePath.continuous,(path k l).somePath.continuous,?_⟩
    intro s t eq
    have sep := d.separate (inside i j) (inside k l) (split i k j l ik jl)
    exact Set.disjoint_left.mp sep ((path i j).somePath_mem s)
      (show p i j s ∈ d.drawn (W k l) by rw [eq]; exact (path k l).somePath_mem t)
  exact net.impossible

theorem excluded (simple : Simple G)
    (draw : ∀ S ⊆ V, S.card ≤ 9*q+6 → Nonempty (GraphImage G S ℂ)) :
    ¬ Model G V q := by
  rintro ⟨W,sub,sz,M,m,three,A,sa,B,sb,C,sc,ab,ac,bc,ba,bb,cc⟩
  obtain ⟨d⟩ := draw _ sub sz
  refine d.obstruction simple m three ![A,B,C] ?_ (q:=q) ?_ ?_
  · intro i
    fin_cases i
    exacts [sa,sb,sc]
  · intro i
    fin_cases i
    exacts [ba,bb,cc]
  · intro i k ne
    fin_cases i <;> fin_cases k <;> first
      | exact (ne rfl).elim
      | exact ab
      | exact ac
      | exact bc
      | exact ab.symm
      | exact ac.symm
      | exact bc.symm

end GraphImage
end Voronoi.Exponent.Plane
