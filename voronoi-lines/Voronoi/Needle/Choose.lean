import Voronoi.Needle.Chord

/-!
# The three roles of each hard triple
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Powers Tickets
variable {R₀ : Trio (Finset S.label) S.label}

theorem chord (u : Hard n K S) (p : Group S c J a t) (sm : c ≤ 1/2)
    (pk : 2 ≤ K) (m : i ∈ S.M) : ∃ x y, Chord S a n K i x y := by
  have b := (u.2 _ m).2.2
  unfold Soft.Large at b
  push Not at b
  obtain ⟨x,h,y,l,d,g,r,_⟩ := b
  have hit : S.Hit i x y := ⟨m,h,l,d⟩
  have short : ShortAt S i x y := (mul_le_mul_of_nonneg_right pk (length_pos hit).le).trans_lt g
  have low : Chords.slope S x y ≤ 1/2 := (p.dir _ m _ l _ m _ h).trans sm
  have small : K*width S i x y < a i*length S i x y ∨
      K*width S i x y < Chords.slope S x y*S.d i := by
    rcases lt_or_ge (K*width S i x y) (a i*length S i x y) with q|q
    · exact .inl q
    right
    rw [← Soft.gap_eq low]
    apply r
    rw [Tilted.measured p.toMeasurements m]
    exact (le_of_eq (by ring : a i*S.d i*length S i x y = a i*length S i x y*S.d i)).trans
      (mul_le_mul_of_nonneg_right q (S.positive_d _ m).le)
  rcases le_total ‖side S i x y‖ ‖side S i y x‖ with q|q
  · exact ⟨x,y,Chord.orient u p sm hit short (max_eq_right q).symm small⟩
  refine ⟨y,x,Chord.orient u p sm hit.symm (Powers.swap short) (max_eq_right q).symm ?_⟩
  rw [Powers.width,max_comm,length_comm,Chords.slope_symm]
  exact small

theorem third (t : i.card = 3) (hit : S.Hit i x y) :
    ∃ z, ({x,y,z} : Finset S.label) = i := by
  have v : ((i.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hit.ne.symm,hit.right⟩),card_erase_of_mem hit.left,t]
  obtain ⟨z,e⟩ := card_eq_one.mp v
  refine ⟨z,?_⟩
  have b := insert_erase (mem_erase.mpr ⟨hit.ne.symm,hit.right⟩)
  rw [e] at b
  rw [b,insert_erase hit.left]

structure Roles (S : Sample R3 χ) (a : Finset S.label → ℝ) (n : ℕ) (K : ℝ)
    (R : Trio (Finset S.label) S.label) : Prop where
  valid : R.Valid S.M
  triple : ∀ i ∈ S.M, R.labels i = i
  short : ∀ i ∈ S.M, Chord S a n K i (R.x i) (R.y i)

theorem roles (u : Hard n K S) (p : Group S c J a t) (sm : c ≤ 1/2)
    (pk : 2 ≤ K) : ∃ R, Roles S a n K R := by
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x y b using fun i m => chord u p sm pk (i:=i) m
  choose! z f using fun i m => third (u.1 _ m) (b i m).hit
  let R : Trio (Finset S.label) S.label := ⟨x,y,z⟩
  have eq (i) (m : i ∈ S.M) : R.labels i = i := by
    refine Eq.trans ?_ (f i m)
    ext w
    simp only [Trio.mem_labels,R,mem_insert,mem_singleton]
  exact ⟨R,⟨fun i m j l t => (eq i m).symm.trans (t.trans (eq j l)),
    fun _ m => (congrArg card (eq _ m)).trans (u.1 _ m)⟩,eq,b⟩

end
end Voronoi.Needle
