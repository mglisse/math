import Voronoi.Spots.Supply
import Voronoi.Double.Marks

/-!
# Summing the records in one color
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors
open Tickets
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {I J : Finset (Finset S.label)} {A : Finset R3} {ε : ℝ} {M : Motion χ}
variable {F B k n h D r : ℕ} {a : Trio (Finset S.label) S.label}
variable {e : Finset S.label → S.label × S.label}


theorem name (three : ∀ i ∈ I, i.card = 3) :
    ∃ a : Trio (Finset S.label) S.label, a.Valid I ∧ ∀ i ∈ I, a.labels i = i := by
  letI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x y z _ _ _ l using fun i m => card_eq_three.mp (three i m)
  let a : Trio (Finset S.label) S.label := ⟨x,y,z⟩
  have g : ∀ i ∈ I, a.labels i = i := by
    intro i m
    exact (by ext; simp [a] : a.labels i = {x i,y i,z i}).trans (l i m).symm
  exact ⟨a,⟨fun i u j v d => (g i u).symm.trans (d.trans (g j v)),
    fun i m => by rw [g i m,three i m]⟩,g⟩

def Good (S : Sample R3 χ) (I : Finset (Finset S.label)) (A : Finset R3)
    (ε : ℝ) (H : Finset ((S.label × S.label) × R3)) :=
  ∀ i ∈ I, ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    ∃ z ∈ A, (((x,y),z) ∈ H ∨ ((y,x),z) ∈ H) ∧ ∃ c ∈ i, dist z (S.Q i c) ≤ ε * S.d i

def bill (n : ℕ) := 3 * (4*n*6*(2+3*(3*n)))

theorem one_color (l : Layout A I (feet S) ε F)
    (sub : ∀ i ∈ I, feet S i ⊆ A) (inc : I ⊆ S.M) (three : ∀ i ∈ I, i.card = 3)
    (q : Depot.Allowed (levels S.n) n (length F M.need) (density (M.price M.need (levels S.n)))) :
    ∃ H : Finset ((S.label × S.label) × R3), H.card ≤ (support S.M).card * bill n ∧ Good S I A ε H := by
  obtain ⟨a,v,eq⟩ := name (S:=S) three
  have h (c) (i) (m : i ∈ I) : S.Hit i (a.pair c i).1 (a.pair c i).2 := by
    have d := v.pair m c
    rw [eq i m] at d
    exact ⟨inc m,d.1,d.2.1,d.2.2⟩
  have size := (card_le_card inc).trans (Needle.size S)
  obtain ⟨R,p,d,b⟩ := table (a:=a) size l.ordered q (fun c => moving M l sub (h c))
  choose t u m using units_bound v l.ordered b d
  obtain ⟨f,s⟩ := l.point sub
  let g (c : Option Bool) i := (a.pair c i,f (t c i))
  refine ⟨univ.biUnion (fun c => I.image (g c)),?_,?_⟩
  · have z := (Double.pairs v eq).trans (Nat.mul_le_mul_left 6 (card_le_card (support_mono inc)))
    have j := p.trans (Nat.mul_le_mul_left _ z)
    have bound (c : Option Bool) (_ : c ∈ univ) :
        (I.image (g c)).card ≤ 4*n*(6*(support S.M).card)*(2+3*(3*n)) := by
      refine le_trans ?_ ((u c).trans (Nat.mul_le_mul_right _ j))
      unfold units
      have k : Knows I (fun i => (a.pair c i,t c i)) (g c) :=
        fun _ _ _ _ e => congrArg (fun z => (z.1,f z.2)) e
      convert k.card using 3
    refine (Storage.union_card_le _ _ bound).trans_eq ?_
    rw [card_univ,Fintype.card_option,Fintype.card_bool,bill]
    ring
  intro i l₀ x hx y hy ne
  obtain ⟨c,w⟩ := a.pairs _ (by rw [eq i l₀]; exact hx) (by rw [eq i l₀]; exact hy) ne
  obtain ⟨mem,z,mz,r⟩ := s i l₀ _ (m c i l₀).1 (m c i l₀).2
  refine ⟨_,mem,?_,?_⟩
  · have r₀ : (a.pair c i,f (t c i)) ∈ univ.biUnion (fun u => I.image (g u)) :=
      mem_biUnion.mpr ⟨c,mem_univ _,mem_image_of_mem (g c) l₀⟩
    rcases w with j|j
    · rw [j] at r₀; exact .inl r₀
    rw [j] at r₀; exact .inr r₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp mz
  rw [exact_width (inc l₀)] at r
  exact ⟨b,hb,r⟩

end
end Voronoi.Spots
