import Voronoi.SpotLists.Ready

/-!
# Assigning a point to each pair in one color
-/

namespace Voronoi.NormalLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Anchors Spots Tickets Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}
variable {p : Plot.Parameters (some d)} {a₁ : Trio (Finset S.label) S.label}
variable {H δ : ℝ}

theorem one_color (l : Layout A I (feet S) ε F)
    (sub : ∀ i ∈ I, feet S i ⊆ A) (inc : I ⊆ S.M) (three : ∀ i ∈ I, i.card = 3)
    (v₀ : SpotLists.Uses A l.rank) (q : SpotLists.Paid d (levels S.n) n) :
    ∃ H : Finset ((S.label × S.label) × R3), H.card ≤ (support S.M).card * bill n ∧ Good S I A ε H := by
  obtain ⟨a,v,eq⟩ := name (S:=S) three
  have h (c) (i) (m : i ∈ I) : S.Hit i (a.pair c i).1 (a.pair c i).2 := by
    have d := v.pair m c
    rw [eq i m] at d
    exact ⟨inc m,d.1,d.2.1,d.2.2⟩
  obtain ⟨C,L,ok,degree,y⟩ := q
  obtain ⟨R,p,d,b⟩ := SpotLists.table (a:=a) l.ordered ok degree
    (fun c => y rfl v₀ sub (h c))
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
end Voronoi.NormalLists
