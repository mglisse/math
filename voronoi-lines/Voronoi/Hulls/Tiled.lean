import Voronoi.Hulls.Colors

/-!
# The count when the contacts have a common padded grid
-/

namespace Voronoi.Hulls

open Finset Exponent Exponent.Count Nearest Budget Orders Short Anchors
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {ι β : Type} [Fintype ι] [LinearOrder ι]
variable {A : Finset R3} {f : Grid A} {w : R3 → ℕ} {g : ι → Finset S.label} {a : ι → ι}
variable {p : ι → R3} {t u : ι} {b D C K L n m : ℕ} {X Y Z : R3}

theorem tiled (V : Motion χ) (pack : Spatial.Packing R3 (64*200+2) D)
    (tiles : Tiles f S.M (feet S) S.d) (bill : Paid K L S) :
    S.M.card ≤ (support S.M).card * Spans.toll (amount 0 D V.need) (levels S.n)
      (density (V.price V.need (levels S.n))) (L*K) := by
  obtain ⟨w,rank⟩ := order f
  let g (i : S.M) := i.val
  obtain ⟨ord,a,p,v⟩ := make S w g fun i => i.property
  obtain ⟨β,z,u,r⟩ := bill
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have eq : univ.image g = S.M := by
    ext x
    exact ⟨fun h => by obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact v.mem j,
      fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩
  have b := Spans.by_color v.low (fun i => S.s.size _ (v.mem i)) (by omega)
    (by have := S.small; omega) sm (v.outer V pack tiles rank) (v.inside r)
    (v.overlap tiles rank u)
  rw [eq] at b
  exact b

theorem linear :
    Spans.toll b m D (L*K) ≤ (L+1) * Spans.toll b m D K := by
  have l : 16*(L*K)+4 ≤ (L+1)*(16*K+4) := by
    rw [add_mul,one_mul,mul_add L,mul_left_comm L 16 K]
    omega
  unfold Spans.toll Spans.expense
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)).trans_eq (by ring)

theorem placed (V : Motion χ) {u : ℕ → ℕ} (m : Repetition.Small u) :
    ∃ v, Repetition.Small v ∧ ∀ (S : Sample R3 χ) (L : ℕ),
      Paid (u (levels S.n)) L S → Placed S →
      S.M.card ≤ (support S.M).card * ((L+1)*v (levels S.n)) := by
  obtain ⟨D,s⟩ := Spatial.packing R3 (64*200+2)
  have c := Repetition.Small.costs (V.slow V.need).density
  refine ⟨_,Spans.toll_small (amount 0 D V.need) c m,?_⟩
  rintro S L x ⟨A,f,y⟩
  exact (tiled V s y x).trans (Nat.mul_le_mul_left _ linear)

end
end Voronoi.Hulls
