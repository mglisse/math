import Voronoi.Ribbon.Local

/-!
# The graph in intervals of radius groups
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C H K M R T ρ κ : ℝ}
variable {n q D l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

theorem rows_test (d : Guard.Table S z g ε b₀ T E) (a : Sites P S N Z c ε b θ h z)
    (u : Joined S z 𝒢 ε g) (V : Motion χ)
    (test : Trial P c ε b n R q f) (huge : 1000000 ≤ ε*R)
    (pos : 1 ≤ R) (high : 400 < T) (gap : 100*R < T*(ε/100)) (many : 2*(V.need+n) < b₀) :
    Sparse univ (fun x y => (x,y) ∈ E) q
      (2^b₀*(V.price V.need (levels S.n)+f (levels S.n))) := by
  have len : Fintype.card Bool * (V.need+n) < b₀ := by simpa using many
  rw [show 2^b₀ = Fintype.card Bool ^ b₀ by simp]
  refine Sparse.steps (Guard.side d) len ?_ ?_
  · intro x y he t
    let e : ↥E := ⟨(x,y),he⟩
    exact ⟨_,e,d.hit t e,rfl⟩
  intro tag r
  cases tag
  · let h := fun t : Fin V.need => Count.tail r (Fin.castAdd n t)
    have mono : StrictMono h := fun _ _ e => (Count.tail r).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    refine ((Guard.moving d (fun _ m _ h => a.spread m h) V high h mono).grow (Nat.le_add_right _ _)).mono ?_
    exact fun _ _ e t => e.2 (Fin.castAdd n t).succ
  · let h := fun t : Fin n => Count.tail r (Fin.natAdd V.need t)
    have mono : StrictMono h := fun _ _ e =>
      (Count.tail r).strictMono (Nat.add_lt_add_left e _)
    refine ((widths d a u test huge pos gap h mono).grow (Nat.le_add_left _ _)).mono ?_
    exact fun _ _ e t => e.2 (Fin.natAdd V.need t).succ

theorem limit (V : Motion χ) (a : Sites P S N Z c ε b θ h z)
    (u : Joined S z 𝒢 ε g) (rank : Anchors.Ranks 𝒢 0 w)
    (test : Trial P c ε b n R (levels S.n) f) (huge : 1000000 ≤ ε*R)
    (pos : 1 ≤ R) (high : 400 < T) (gap : 100*R < T*(ε/100)) (many : 2*(V.need+n) < b₀)
    (pack : Spatial.Packing (R3 × ℝ) ((2+2/(ε/100))*512/(ε/100)) D)
    (pk : Spatial.Packing (R3 × ℝ) (64*T+2) k₀) :
    Timeline.Limit univ (Timeline.contract (w ∘ place S z ∘ g) (occurrences S.M))
      (Anchors.amount (D*2+1) k₀ (b₀+1)) (Guard.cost V b₀ f (levels S.n)) := by
  rintro E _ ⟨r,m,l⟩
  rcases E.eq_empty_or_nonempty with rfl|ne
  · intro l; simp
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr ne
  choose i mi xi using fun t e => mem_image.mp (m t e)
  have inside (t) (e : E) : i t e ∈ S.M := (mem_occurrences.mp (mi t e)).1
  have t : Nonempty (Guard.Table S z g ε b₀ T E) := by
    refine u.select (h:=i) pack pk (by linarith only [high]) (by linarith only [pos,gap])
      (by simp) rank inside (fun t e => Sample.hit (mi t e)) ?_
    exact fun t u lt e c => (xi t e).trans_lt ((l _ _ lt e c).trans_eq (xi _ _).symm)
  obtain ⟨d⟩ := t
  exact cheap (rows_test d a u V (q:=levels S.n) test huge
    pos high gap many) S.rank_size (fun _ r => r)

end
end Voronoi.Ribbon
