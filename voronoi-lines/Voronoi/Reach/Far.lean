import Voronoi.Reach.Jump

/-!
# Bounding a fixed word when one reach is long
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

abbrev Digit (h : ℕ) := Band h × Bool × Bool

def ratio (g : Digit h) := level g.1.val

structure Far (o : Scene α h) (L R : α → α) (x y : α) (g : Digit h) : Prop where
  le : o.dist (L y) y ≤ o.dist x (R x)
  group : far (o.dist x (R x)) (o.dist (L y) y) (o.dist x y) (ratio g) g.2.1
  same : o.sign L x y = g.2.2

structure Long (X : Fin b → Scene α h) (G : α → α → Prop) (L R : α → α)
    (g : Fin b → Digit h) (x y : α) : Prop where
  refs : Refs X G L R x y
  size : ∀ i, Far (X i) L R x y (g i)

variable {g : Fin b → Digit h}

/-- A shorter edge ending at v amplifies the growth from uv to uy. -/
theorem step (p : Checks X G k)
    (f : Long X G L R g w v) (e : Long X G L R g u v) (a : Long X G L R g u y) :
    Usually (6*k) (fun i => (X i).r u < (X i).r w → (X i).r v < (X i).r y →
      ratio (g i)*(X i).dist u v < (X i).dist u y) := by
  refine (jump p f.refs e.refs a.refs).imp ?_
  intro i r uw vy
  have high := r uw vy ((e.size i).same.trans (a.size i).same.symm)
  have short : (X i).dist u v < (X i).dist (L v) v := by
    have := e.refs.lo i
    have := e.refs.inc i
    unfold Scene.dist
    omega
  exact (far_factor (f.size i).group (e.size i).group (f.size i).le short).trans_lt high

/-- At the second endpoint there is a fixed shorter edge on the indicated layers. -/
def Follows (X : Fin b → Scene α h) (F : α → α → Prop)
    (U : Finset (Fin b)) (u v : α) :=
  F u v ∧ ∃ w, F w v ∧ ∀ i ∈ U, (X i).r u < (X i).r w

def loss (k : ℕ) := 3*(3*(6*k))

theorem two [Fintype α] (p : Checks X G k)
    (incl : ∀ ⦃x y⦄, F x y → Long X G L R g x y)
    (U : Finset (Fin b)) (big : loss k < U.card) (u : α) :
    (univ.filter (Follows X F U u)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,mx,my,mz,xy,xz,yz⟩ := two_lt_card_iff.mp h
  let S : Finset α := {x,y,z}
  have cap : S.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  have sub : S ⊆ univ.filter (Follows X F U u) :=
    insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz))
  have ok (v) (m : v ∈ S) := (mem_filter.mp (sub m)).2
  have fit (v) (m : v ∈ S) := incl (ok v m).1
  have every (v) (mv : v ∈ S) (y) (my : y ∈ S) :
      Usually (6*k) (fun i => i ∈ U → (X i).r v < (X i).r y →
        ratio (g i)*(X i).dist u v < (X i).dist u y) := by
    obtain ⟨w,f,ord⟩ := (ok v mv).2
    exact (step p (incl f) (fit v mv) (fit y my)).imp fun i a hi => a (ord i hi)
  obtain ⟨i,hi,t⟩ := (Usually.all cap fun v mv => Usually.all cap (every v mv)).meet big
  let r (a : α) := ((X i).r a : ℝ)
  have inj : Function.Injective r := (Nat.cast_injective (R:=ℝ)).comp (X i).inj
  obtain ⟨a,b,c,ha,hb,hc,ab,bc⟩ := sort_three r (inj.ne xy) (inj.ne xz) (inj.ne yz)
  have d := t a ha b hb hi (Nat.cast_lt.mp ab)
  have e := t b hb c hc hi (Nat.cast_lt.mp bc)
  exact far_twice ((fit c hc).size i).group ((fit a ha).size i).group e d

end
end Voronoi.Reach
