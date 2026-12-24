import Voronoi.Subsets.Restriction

/-!
# Why every subset with the same roles can be counted together
-/

namespace Voronoi.Subsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β : Type} [Fintype α] [LinearOrder α]
variable {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {W : Finset (Finset S.label)} {F : Finset (Fin (S.k+2))}
variable {k n b D C K L : ℕ} {u v : ℕ → ℕ} {c : β}
variable {X Y Z : R3} {d h r : ℝ}

def Projected (S : Sample R3 χ) (P : Test β) (F : Finset (Fin (S.k+2))) (c : β)
    (T : Finset S.label) :=
  ∃ i ∈ S.M, T ⊆ i ∧ 3 ≤ T.card ∧ T.image S.color = F ∧ P c S.L T (S.X i)

variable {P : Test β}

namespace Projected
variable (p : Projected S P F c T)
include p

theorem keep : ∀ x ∈ T, S.color x ∈ F := by
  obtain ⟨_,_,_,_,rfl,_⟩ := p
  exact fun _ m => mem_image_of_mem _ m

theorem size : T.card = F.card ∧ 3 ≤ F.card ∧ F.card ≤ 4 := by
  obtain ⟨i,m,s,n,rfl,_⟩ := p
  rw [card_image_of_injOn ((S.s.inj i m).mono s)]
  exact ⟨rfl,n,(card_le_card s).trans (S.cap _ m)⟩

omit p in
theorem exact {S : Sample R3} {F : Finset (Fin (S.k+2))} {T : Finset S.label} (p : Projected S P F c T) (stable : Stable P) :
    let q := fun x => S.color x ∈ F
    ∃ X, Exact (fun x : Subtype q => S.L x.val) (T.subtype q) X ∧
      P c (fun x : Subtype q => S.L x.val) (T.subtype q) X := by
  have b := p.keep
  obtain ⟨i,m,s,n,r,z⟩ := p
  refine ⟨S.X i,restrict_exact (S.s.mark _ m).wins s (card_pos.mp (by omega)) b ?_,
    stable b z⟩
  intro x hx t
  rw [← r] at t
  obtain ⟨y,hy,e⟩ := mem_image.mp t
  exact S.s.inj i m (s hy) hx e ▸ hy

end Projected

theorem cost {S : Sample R3} {F : Finset (Fin (S.k+2))} {W : Finset (Finset S.label)} (counts : ExactCount P u) (stable : Stable P)
    (h : ∀ T ∈ W, Projected S P F c T) :
    W.card ≤ (support W).card * u (levels S.n) := by
  rcases W.eq_empty_or_nonempty with rfl|⟨T,m⟩
  · simp
  let q := fun x => S.color x ∈ F
  have keep : ∀ U ∈ W, ∀ x ∈ U, q x := fun _ hU => (h _ hU).keep
  obtain ⟨e,l,r⟩ := (h T m).size
  have p : 1 ≤ Fintype.card (Subtype q) := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
    exact Fintype.card_pos_iff.mpr ⟨⟨x,keep _ m _ hx⟩⟩
  have budget := counts p S.n (Fintype.card_subtype_le q) _ (skew q S.skew)
    (F.card-2) (by omega) (by omega) c (W.image (Finset.subtype q))
  rw [← card_restrict keep]
  refine (budget ?_).trans (Nat.mul_le_mul_right _ (cost_restrict _ _))
  intro V mv
  obtain ⟨U,mu,rfl⟩ := mem_image.mp mv
  refine ⟨?_,(h U mu).exact stable⟩
  rw [← card_map (Function.Embedding.subtype q),subtype_map_of_mem (keep U mu),
    (h U mu).size.1]
  omega

end
end Voronoi.Subsets
