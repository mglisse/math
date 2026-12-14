import Voronoi.Arbitrary.Drawing

/-!
# A sparse graph on representatives from at most three choices per tie
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Plane Layers

variable [Fintype α] {Y : Finset R3} {F : R3 → Finset α} {Z : Rep α → R3}

def Selected (L : α → Site R3) (x : R3) (t : ℝ) (Y : Finset R3) (F : R3 → Finset α) :=
  ∀ y ∈ Y, (F y).card ≤ 3 ∧ ∀ i ∈ F y, Spoke L x t y i

def EdgeAt (L : α → Site R3) (x : R3) (F : R3 → Finset α) (y : R3) (a b : Rep α) :=
  a.1 ∈ F y ∧ b.1 ∈ F y ∧ key L x y a.1 = a ∧ key L x y b.1 = b

def Edge (L : α → Site R3) (x : R3) (Y : Finset R3) (F : R3 → Finset α) (a b : Rep α) :=
  a ≠ b ∧ ∃ y ∈ Y, EdgeAt L x F y a b

theorem edge_simple : Simple (Edge L x Y F) := by
  constructor
  · rintro a b ⟨d,y,m,h,g,e,q⟩
    exact ⟨d.symm,y,m,g,h,q,e⟩
  · exact fun _ h => h.1 rfl

theorem edge_keys (m : y ∈ Y) (a : i ∈ F y) (b : j ∈ F y) (ne : i ≠ j) :
    Edge L x Y F (key L x y i) (key L x y j) :=
  ⟨fun e => ne (congrArg Prod.fst e),y,m,a,b,rfl,rfl⟩

namespace Selected

variable (pick : Selected L x t Y F) (D : Drawing L x t Y)

def arc (D : Drawing L x t Y) (F : R3 → Finset α) (a b : Rep α) :=
  {z | ∃ y ∈ Y, EdgeAt L x F y a b ∧ z ∈ D.arc y a.1 ∪ D.arc y b.1}

include pick D in
theorem drawn (V : Finset (Rep α)) : Nonempty (GraphImage (Edge L x Y F) V ℂ) := by
  refine ⟨D.place,arc D F,?_,?_⟩
  · rintro a _ b _ ⟨_,y,m,p,q,u,v⟩
    have r := D.path y m _ ((pick y m).2 a.1 p)
    have w := D.path y m _ ((pick y m).2 b.1 q)
    rw [u] at r
    rw [v] at w
    exact (r.symm.mono (show D.arc y a.1 ⊆ arc D F a b from
      fun _ h => ⟨y,m,⟨p,q,u,v⟩,.inl h⟩)).trans
      (w.mono (fun _ h => ⟨y,m,⟨p,q,u,v⟩,.inr h⟩))
  · intro a _ b _ ab c _ d _ cd ac ad bc bd
    apply Set.disjoint_left.mpr
    rintro z ⟨y,m,⟨ha,hb,ea,eb⟩,r⟩ ⟨w,n,⟨hc,hd,ec,ed⟩,v⟩
    have diff : y ≠ w := by
      intro e
      subst w
      let g := key L x y
      have sub : ({a,b,c,d} : Finset (Rep α)) ⊆ (F y).image g :=
        Finset.insert_subset (mem_image.mpr ⟨_,ha,ea⟩) (Finset.insert_subset (mem_image.mpr ⟨_,hb,eb⟩)
          (Finset.insert_subset (mem_image.mpr ⟨_,hc,ec⟩)
            (Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨_,hd,ed⟩))))
      have l := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (pick y m).1)
      have k := Finset.card_eq_four.mpr ⟨a,b,c,d,ab.1,ac,ad,bc,bd,cd.1,rfl⟩
      omega
    have split (p q : Rep α) (hp : p.1 ∈ F y) (hq : q.1 ∈ F w)
        (ep : key L x y p.1 = p) (eq : key L x w q.1 = q) (ne : p ≠ q) :
        Disjoint (D.arc y p.1) (D.arc w q.1) :=
      D.apart _ m _ n _ _ ((pick y m).2 _ hp) ((pick w n).2 _ hq) diff (by rwa [ep,eq])
    rcases r with r|r <;> rcases v with v|v
    · exact Set.disjoint_left.mp (split a c ha hc ea ec ac) r v
    · exact Set.disjoint_left.mp (split a d ha hd ea ed ad) r v
    · exact Set.disjoint_left.mp (split b c hb hc eb ec bc) r v
    · exact Set.disjoint_left.mp (split b d hb hd eb ed bd) r v

include pick in
theorem orient [Nonempty α] (c : Allowance (Fintype.card α) d G) (l : Link L x t Z) :
    ∃ out : Rep α → Finset (Rep α), (∀ a, (out a).card ≤ d) ∧
      ∀ y ∈ Y, ∀ i ∈ F y, ∀ j ∈ F y, i ≠ j →
        key L x y j ∈ out (key L x y i) ∨ key L x y i ∈ out (key L x y j) := by
  let q := 2*Fintype.card α
  have h : q ≤ 2^q := (Nat.lt_two_pow_self (n:=q)).le
  obtain ⟨E⟩ := l.drawing Y
  let V := (Finset.univ : Finset (Rep α))
  have small : V.card ≤ 2^q := by
    simpa only [q,V,Rep,card_univ,Fintype.card_prod,Fintype.card_bool,mul_comm] using h
  have ex : ¬ Model (Edge L x Y F) V q :=
    GraphImage.excluded edge_simple (fun W _ _ => pick.drawn E W)
  obtain ⟨out,g,w⟩ := Layers.orient edge_simple small (by decide : 1 ≤ 2) ex
  exact ⟨out,fun a => (g a).1.trans c.sphere,fun _ m _ a _ r ne =>
    w _ (mem_univ _) _ (mem_univ _) (edge_keys m a r ne)⟩

end Selected

end Voronoi.Arbitrary
