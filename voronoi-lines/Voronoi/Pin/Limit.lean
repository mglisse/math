import Voronoi.Pin.Local

/-!
# Counting the graph shared by intervals of groups
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

theorem rows_test (d : Table S N θ ρ z g b T E) (a : Sites τ θ ρ N S z)
    (u : Joined S N θ ρ z 𝒢 g) (V : Motion) (sm : 402*θ ≤ δ) (test : Trial τ ρ δ R n f)
    (pos : 1 ≤ R) (huge : 100000 ≤ ρ*R) (high : 800 < T)
    (gap : 100*R < T*(ρ/100)) (many : 2*(V.need+n) < b) :
    Sparse univ (fun x y => (x,y) ∈ E) q
      (2^b*(V.price V.need (levels S.n)+f (levels S.n))) := by
  have len : Fintype.card Bool * (V.need+n) < b := by simpa using many
  rw [show 2^b = Fintype.card Bool ^ b by simp]
  refine Sparse.steps (side d) len ?_ ?_
  · intro x y he t
    let e : ↥E := ⟨(x,y),he⟩
    exact ⟨_,e,d.hit t e,rfl⟩
  intro tag r
  cases tag
  · let h := fun t : Fin V.need => Count.tail r (Fin.castAdd n t)
    have mono : StrictMono h := fun _ _ e => (Count.tail r).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    refine ((far d a V high (r 0) h mono (fun _ => first_tail _ _)).grow (Nat.le_add_right _ _)).mono ?_
    exact fun _ _ e => ⟨e.2 0,fun t => e.2 (Fin.castAdd n t).succ⟩
  · let h := fun t : Fin n => Count.tail r (Fin.natAdd V.need t)
    have mono : StrictMono h := fun _ _ e =>
      (Count.tail r).strictMono (Nat.add_lt_add_left e _)
    refine ((widths d a u sm test pos huge gap h mono).grow (Nat.le_add_left _ _)).mono ?_
    exact fun _ _ e t => e.2 (Fin.natAdd V.need t).succ

theorem limit (V : Motion) (a : Sites τ θ ρ N S z)
    (u : Joined S N θ ρ z 𝒢 g) (rank : Anchors.Ranks 𝒢 0 w)
    (sm : 402*θ ≤ δ) (test : Trial τ ρ δ R n f)
    (pos : 1 ≤ R) (huge : 100000 ≤ ρ*R) (high : 800 < T)
    (gap : 100*R < T*(ρ/100)) (many : 2*(V.need+n) < b)
    (pack : Spatial.Packing ((R3 × R3) × ℝ) ((2+2/(ρ/100))*512/(ρ/100)) D)
    (pk : Spatial.Packing ((R3 × R3) × ℝ) (64*T+2) k₀) :
    Timeline.Limit univ (Timeline.contract (w ∘ plot (stretch N θ) S.d z ∘ g) (occurrences S.M))
      (Anchors.amount (D*2+1) k₀ (b+1)) (Guard.cost V b f (levels S.n)) := by
  rintro E _ ⟨r,m,l⟩
  rcases E.eq_empty_or_nonempty with rfl|ne
  · intro l; simp
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr ne
  choose i mi xi using fun t e => mem_image.mp (m t e)
  have inside (t) (e : E) : i t e ∈ S.M := (mem_occurrences.mp (mi t e)).1
  have t : Nonempty (Table S N θ ρ z g b T E) := by
    refine u.select (h:=i) pack pk (by linarith only [high]) (by linarith only [pos,gap])
      (by simp) rank inside (fun t e => Sample.hit (mi t e)) ?_
    exact fun t u lt e c => (xi t e).trans_lt ((l _ _ lt e c).trans_eq (xi _ _).symm)
  obtain ⟨d⟩ := t
  exact cheap (rows_test d a u V (q:=levels S.n) sm test pos huge high gap many) S.rank_size (fun _ r => r)

end
end Voronoi.Pin
