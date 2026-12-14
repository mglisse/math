import Voronoi.Levels.Fourth

/-!
# A vertex pays for at most four successful tests
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {P : Finset R3} {A : Finset (R3 × R3)} {E : Finset ((R3 × R3) × α)}
  {a : R3 × R3}

open Draw

variable {e f : (R3 × R3) × α}

def Backup (L B : α → Site R3) (P : Finset R3) (V : Finset α)
    (e : (R3 × R3) × α) :=
  V ∩ extras L e.1 = {e.2} ∧
  ∃ U ⊆ winners L e.1.2, U ⊆ V ∧ Triple L U e.1.1 ∧ Reached B V U (patch P e.1.1)

def Record (L B : α → Site R3) (P : Finset R3) (V : Finset α)
    (e : (R3 × R3) × α) (C : Cell (sample B V)) (R : Finset V) :=
  V ∩ extras L e.1 = {e.2} ∧ (∃ z ∈ C.part, z ∈ patch P e.1.1) ∧
  ∃ U ⊆ winners L e.1.2, U ⊆ V ∧ Triple L U e.1.1 ∧ inside V U = R

theorem Backup.has (h : Backup L B P V e) (g : Generic (sample B V)) :
    ∃ C : Cell (sample B V), C.labels.card = 4 ∧
      ∃ R ∈ C.labels.powersetCard 3, Record L B P V e C R := by
  obtain ⟨eq,U,m,n,u,z,w,p⟩ := h
  have t := exact_winners (sample B V) z
  have l := Finset.card_lt_card p
  have b := g.bound _ _ t
  rw [inside_card n,u.card] at l
  exact ⟨Cell.of_win t,(by change (winners _ _).card = 4; omega),inside V U,
    mem_powersetCard.mpr ⟨p.1,(inside_card n).trans u.card⟩,eq,⟨z,t.mem,w⟩,U,m,n,u,rfl⟩

theorem Ends.unique (h : Ends L P A) (g : Generic (sample B V))
    (me : e.1 ∈ A) (mf : f.1 ∈ A)
    {C : Cell (sample B V)} (n : C.labels.card = 4) {R : Finset V}
    (a : Record L B P V e C R) (b : Record L B P V f C R) : e = f := by
  obtain ⟨ea,⟨z,iz,az⟩,U,s,u,tr,l⟩ := a
  obtain ⟨eb,⟨y,iy,by'⟩,T,t,v,_,r⟩ := b
  have xy := patch_eq (h.point _ me).center (h.point _ mf).center az
    ((Cell.generic_four g n iz iy) ▸ by')
  have te := inside_inj u v (l.trans r.symm)
  have eq := h.triple _ me _ mf xy U tr s (te.symm ▸ t)
  rw [eq] at ea
  exact Prod.ext eq (Finset.singleton_inj.mp (ea.symm.trans eb))

def Pays (L B : α → Site R3) (P : Finset R3) (V : Finset α)
    (e : (R3 × R3) × α) (C : Cell (sample B V)) :=
  C.labels.card = 4 ∧ ∃ R ∈ C.labels.powersetCard 3, Record L B P V e C R

theorem Ends.paid (h : Ends L P A) (c : GenericCost (Fintype.card α) G)
    (g : Generic (sample B V)) (sub : ∀ e ∈ E, e.1 ∈ A)
    (hit : ∀ e ∈ E, Backup L B P V e) : E.card ≤ (4*G)*V.card^2 := by
  by_cases ne : E.Nonempty
  · obtain ⟨e,he⟩ := ne
    obtain ⟨_,U,_,m,q,_⟩ := hit e he
    have pos : 1 ≤ Fintype.card V := by
      rw [Fintype.card_coe]
      have a := Finset.card_le_card m
      rw [q.card] at a
      omega
    let W := (Finset.univ : Finset (Cell (sample B V)))
    have bound : W.card ≤ G * V.card^2 := by
      simpa only [W,card_univ,Fintype.card_coe] using
        c pos (by simpa only [Fintype.card_coe] using card_le_univ V) _ g
    let Q := Pays L B P V
    refine le_trans (b:=W.card*4) ?_ ((Nat.mul_le_mul_right 4 bound).trans_eq (by ring))
    refine pay_flat (P:=Q) ?_ ?_
    · intro a ha
      obtain ⟨C,p⟩ := (hit a ha).has g
      exact ⟨C,mem_univ _,p⟩
    intro C _
    by_cases four : C.labels.card = 4
    · have r : (C.labels.powersetCard 3).card = 4 := by rw [card_powersetCard,four]; decide
      refine le_trans (b:=(C.labels.powersetCard 3).card) ?_ r.le
      refine pay_one (P:=fun a R => Record L B P V a C R)
        (fun _ m => (mem_filter.mp m).2.2) ?_
      intro a ha b hb _ _ p q
      exact h.unique g (sub a (mem_filter.mp ha).1) (sub b (mem_filter.mp hb).1) four p q
    · suffices E.filter (fun a => Q a C) = ∅ by simp [this]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun _ m => four (mem_filter.mp m).2.1
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem Ends.successes (h : Ends L P A) (c : GenericCost (Fintype.card α) G)
    (sub : ∀ e ∈ E, e.1 ∈ A) (f : α → Color b) (hit : ∀ e ∈ E, Success L P e f) :
    E.card ≤ (4*G)*(kept Finset.univ f).card^2 := by
  let V := kept Finset.univ f
  have joint : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L (shift f) t),
      ∀ e ∈ E, Backup L B P V e := by
    simp_rw [E.eventually_all]
    intro e m
    obtain ⟨a,U,q,u,r,p⟩ := hit e m
    filter_upwards [p] with t b
    filter_upwards [b] with B v
    exact ⟨a,U,q,u,r,v⟩
  obtain ⟨_,joint⟩ := joint.exists
  obtain ⟨_,g,w⟩ := sample_generic V joint
  exact h.paid c g sub w

end Voronoi.Levels
