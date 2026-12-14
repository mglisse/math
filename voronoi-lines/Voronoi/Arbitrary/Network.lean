import Voronoi.Arbitrary.Drawing

/-!
# Two common ties obstruct a third row of three independent paths
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Plane
open scoped unitInterval

theorem no_rectangle {a b c : ℂ} {B : Three → ℂ} {D E F : Three → Set ℂ}
    (p : ∀ j, JoinedIn (D j) a (B j))
    (q : ∀ j, JoinedIn (E j) b (B j))
    (r : ∀ j, JoinedIn (F j) c (B j))
    (u : ∀ i j, i ≠ j → Disjoint (D i) (E j))
    (v : ∀ i j, i ≠ j → Disjoint (D i) (F j))
    (w : ∀ i j, i ≠ j → Disjoint (E i) (F j)) : False := by
  let A : Three → ℂ := ![a,b,c]
  let R : Three → Three → Set ℂ := ![D,E,F]
  have paths (i j : Three) : JoinedIn (R i j) (A i) (B j) := by
    fin_cases i
    exacts [p j,q j,r j]
  have sep (i k j l : Three) (d : i ≠ k) (e : j ≠ l) : Disjoint (R i j) (R k l) := by
    fin_cases i <;> fin_cases k <;> first
      | exact (d rfl).elim
      | exact u j l e
      | exact v j l e
      | exact w j l e
      | exact (u l j e.symm).symm
      | exact (v l j e.symm).symm
      | exact (w l j e.symm).symm
  let f (i j : Three) (s : I) := (paths i j).somePath s
  have n : Network A B f := by
    refine ⟨fun i j => (paths i j).somePath.source,fun i j => (paths i j).somePath.target,?_⟩
    intro i k j l d e
    refine ⟨(paths i j).somePath.continuous,(paths k l).somePath.continuous,?_⟩
    intro s t g
    exact Set.disjoint_left.mp (sep i k j l d e) ((paths i j).somePath_mem s)
      (show f i j s ∈ R k l by rw [g]; exact (paths k l).somePath_mem t)
  exact n.impossible

variable [Fintype α] {Y : Finset R3} {Z : Rep α → R3}

theorem key_ne {i j : α} (d : i ≠ j) : key L x y i ≠ key L x z j :=
  fun e => d (congrArg Prod.fst e)

theorem Drawing.no_three (D : Drawing L x t Y)
    {f : Three → α} {g : Three → R3} {a : Rep α}
    (inj : Function.Injective f) (diff : ∀ j, f j ≠ a.1)
    (alone : ∀ j, Alone L (winners L x) x (f j))
    (m : y ∈ Y) (n : z ∈ Y) (yz : y ≠ z) (u : ∀ j, g j ∈ Y)
    (yp : ∀ j, y ≠ g j) (zp : ∀ j, z ≠ g j)
    (p : ∀ j, Spoke L x t y (f j)) (q : ∀ j, Spoke L x t z (f j))
    (r : ∀ j, Spoke L x t (g j) (f j))
    (s : ∀ j, Spoke L x t (g j) a.1) (e : ∀ j, key L x (g j) a.1 = a) : False := by
  let B (j) := D.place (f j,true)
  let F (j) := D.arc (g j) a.1 ∪ D.arc (g j) (f j)
  have simple (v) (mv : v ∈ Y) (j) (h : Spoke L x t v (f j)) :
      JoinedIn (D.arc v (f j)) (D.hub v) (B j) := by
    have d := D.path v mv _ h
    rw [key_alone (alone j)] at d
    exact d
  have third (j) : JoinedIn (F j) (D.place a) (B j) := by
    have h := D.path _ (u j) _ (s j)
    rw [e j] at h
    exact (h.symm.mono Set.subset_union_left).trans
      ((simple _ (u j) j (r j)).mono Set.subset_union_right)
  have split (v) (mv : v ∈ Y) (k) (h : Spoke L x t v (f k)) (j) (d : k ≠ j)
      (vg : v ≠ g j) : Disjoint (D.arc v (f k)) (F j) := by
    rw [show F j = _ from rfl,Set.disjoint_union_right]
    exact ⟨D.apart _ mv _ (u j) _ _ h (s j) vg (key_ne (diff k)),
      D.apart _ mv _ (u j) _ _ h (r j) vg (key_ne (fun l => d (inj l)))⟩
  exact no_rectangle (fun j => simple _ m j (p j)) (fun j => simple _ n j (q j)) third
    (fun i j d => D.apart _ m _ n _ _ (p i) (q j) yz (key_ne (fun l => d (inj l))))
    (fun i j d => split _ m i (p i) j d (yp j))
    (fun i j d => split _ n i (q i) j d (zp j))

/-- Three labels can win together at at most sixteen points of the small sphere.
Each label has two possible representatives. Three points using the same
three representatives would draw a forbidden plane network. -/
theorem Link.fixed_triple [Nonempty α] (l : Link L x t Z) (k : U.card = 3)
    (h : ∀ y ∈ Y, dist y x = t ∧ U ⊆ winners L y) : Y.card ≤ 16 := by
  let e := (Fintype.equivFinOfCardEq (α:=↥U) (n:=3) (by simpa using k)).symm
  let f (j : Three) := (e j).val
  have inj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  let code (y : R3) (j : Three) := (key L x y (f j)).2
  obtain ⟨D⟩ := l.drawing Y
  have spoke (y) (m : y ∈ Y) (j) : Spoke L x t y (f j) :=
    ⟨(h y m).1,(by decide : 2 ≤ 3).trans (k.ge.trans (card_le_card (h y m).2)),
      (h y m).2 (e j).property⟩
  have split (y z) (m : y ∈ Y) (n : z ∈ Y) (ne : y ≠ z) (i j) (q : i ≠ j) :
      Disjoint (D.arc y (f i)) (D.arc z (f j)) :=
    D.apart _ m _ n _ _ (spoke _ m i) (spoke _ n j) ne (key_ne (fun v => q (inj v)))
  refine (pay_finite code (A:=Y) (n:=2) ?_).trans (by decide)
  intro w
  let B (j) := D.place (f j,w j)
  have path (y) (m : y ∈ Y.filter fun y => code y = w) (j) :
      JoinedIn (D.arc y (f j)) (D.hub y) (B j) := by
    obtain ⟨n,u⟩ := mem_filter.mp m
    have q : key L x y (f j) = (f j,w j) := Prod.ext rfl (congrFun u j)
    have path_y := D.path _ n _ (spoke _ n j)
    rw [q] at path_y
    exact path_y
  by_contra! p
  obtain ⟨W,sub,r⟩ := exists_subset_card_eq (show 3 ≤ _ from p)
  obtain ⟨a,b,c,ab,ac,bc,g⟩ := card_eq_three.mp r
  rw [g,Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff] at sub
  obtain ⟨a',b',c'⟩ := sub
  have ma := (Finset.mem_filter.mp a').1
  have mb := (Finset.mem_filter.mp b').1
  have mc := (Finset.mem_filter.mp c').1
  exact no_rectangle (path _ a') (path _ b') (path _ c')
    (split _ _ ma mb ab) (split _ _ ma mc ac) (split _ _ mb mc bc)

end Voronoi.Arbitrary
