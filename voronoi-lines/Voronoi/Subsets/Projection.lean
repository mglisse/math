import Voronoi.Subsets.Roles
import Voronoi.Subsets.Record

/-!
# Counting the projections of marked sets with extra winners

Choose one containing mark for each subset. Its center and checks
may be reused. Uniqueness needs the common color set of the subsets.
-/

namespace Voronoi.Subsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {β : Type} {χ : Option ℕ} {d : ℕ} {P : Test β} {c : β}
variable {S : Sample R3 (some d)} {W : Finset (Finset S.label)} {F : Finset (Fin (S.k+2))}

theorem projection (h : ∀ T ∈ W, Projected S P F c T) :
    ∃ X, Recorded d S.L W X S.color ∧ (∀ T ∈ W, Weak S.L T (X T)) ∧
      (∀ T ∈ W, Set.InjOn S.color (T : Set S.label)) ∧
      (∀ T ∈ W, T.image S.color = F) ∧ ∀ T ∈ W, P c S.L T (X T) := by
  have h₀ := h
  choose! f m sub n cols test using h₀
  have a : Recorded d S.L S.M S.X S.color := S.s.checks
  refine ⟨S.X ∘ f,⟨?_,?_,?_⟩,fun _ l x b =>
    (S.s.mark _ (m _ l)).wins x (sub _ l b),
    fun _ l => (S.s.inj _ (m _ l)).mono (sub _ l),cols,test⟩
  · exact fun _ l x b y u => a.separate _ (m _ l) x (sub _ l b) y (sub _ l u)
  · intro U u T t eq i p j q ne b g
    have e : f U = f T :=
      a.once _ (m _ u) _ (m _ t) eq _ (sub _ u p) _ (sub _ u q) ne (sub _ t b) (sub _ t g)
    apply eq_of_subset_of_card_le _ ((h _ t).size.1.trans (h _ u).size.1.symm).le
    intro x l
    obtain ⟨y,r,w⟩ := mem_image.mp (show S.color x ∈ T.image S.color by
      rw [cols _ t,← cols _ u]; exact mem_image_of_mem _ l)
    have z := S.s.inj _ (m _ t) (sub _ t r) (show x ∈ f T from e ▸ sub _ u l) w
    exact z ▸ r
  intro V
  obtain ⟨Z,y,g⟩ := a.tests V
  exact ⟨Z,y,fun _ l out x b z r => g _ (m _ l) out x (sub _ l b) z (sub _ l r)⟩

def Bill (χ : Option ℕ) (P : Test β) (u : ℕ → ℕ) :=
  ∀ (S : Sample R3 χ) (F : Finset (Fin (S.k+2))) (c : β) (W : Finset (Finset S.label)),
    (∀ T ∈ W, Projected S P F c T) → W.card ≤ (support W).card * u (levels S.n)

theorem bills_at {j₀ : ℕ} (stable : Stable P) (b : Guard.Bound (χ:=χ) (Valid P) (Agreement.Bound j₀)) :
    ∃ u, Agreement.Bound j₀ u ∧ Bill χ P u := by
  cases χ with
  | none =>
    obtain ⟨u,s,g⟩ := exact_count_at b
    exact ⟨u,s,fun _ _ _ _ h => cost g stable h⟩
  | some d =>
    obtain ⟨f,s,g⟩ := b
    obtain ⟨v,a₀,y⟩ := s.cover
    refine ⟨v,a₀,?_⟩
    intro S F c W h
    rcases W.eq_empty_or_nonempty with z|⟨J,t⟩
    · simp [z]
    obtain ⟨X,r,v,a,l,q⟩ := projection h
    obtain ⟨w,j,u⟩ := (h J t).size
    let pred := fun x => S.color x ∈ F
    have keep : ∀ T ∈ W, ∀ x ∈ T, pred x := fun _ hT => (h _ hT).keep
    obtain ⟨p,hp⟩ := restrict_colors r v a l (show F.card = F.card-2+2 by omega)
    have pos : 1 ≤ Fintype.card (Subtype pred) := by
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < J.card)
      exact Fintype.card_pos_iff.mpr ⟨⟨x,keep J t _ hx⟩⟩
    let R : Sample R3 (some d) := ⟨Subtype pred,pos,fun x => S.L x.val,
      fun i j ne => S.sites i.val j.val (fun e => ne (Subtype.ext e)),
      F.card-2,by omega,by omega,W.image (Finset.subtype pred),p⟩
    have z : Valid P R := by
      refine ⟨c,?_⟩
      intro T m
      obtain ⟨i,e,rfl⟩ := mem_image.mp m
      change P c (fun x : Subtype pred => S.L x.val) (i.subtype pred) (p.center (i.subtype pred))
      rw [hp i e]
      exact stable (keep i e) (q i e)
    have high : levels R.n ≤ levels S.n := Nat.succ_le_succ
      (Nat.log_mono_right (Nat.pow_le_pow_left (Fintype.card_subtype_le pred) _))
    exact (card_restrict keep).symm.le.trans ((g R z).trans (Nat.mul_le_mul (cost_restrict W pred)
      (y high)))

theorem bills (stable : Stable P) (b : Guard.Bound (χ:=χ) (Valid P)) :
    ∃ u, Repetition.Small u ∧ Bill χ P u := by
  obtain ⟨f,s,y⟩ := b
  obtain ⟨u,p,t⟩ := bills_at (χ:=χ) stable ⟨f,s.iterated,y⟩
  exact ⟨u,p.small,t⟩

end
end Voronoi.Subsets
