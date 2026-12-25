import Voronoi.ListCopies.Tags

/-!
# Preserving roles, incidences, and observations
-/

namespace Voronoi.ListCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}

structure Model (T : Table S Z n) (V : Bool → Z → β) (F : Finset Z)
    (P : ListData S n K) (f : Z → Edge S) : Prop where
  label : ∀ e a, site (f e) a = T.label e a
  same : ∀ a, ∀ e ∈ F, ∀ x ∈ F, side a (f e) = side a (f x) ↔ V a e = V a x
  base : ∀ e ∈ F, P.base (f e) = T.C e
  step : ∀ e ∈ F, ∀ i, P.next (f e) i = T.X i e

theorem lift (q : Valid T V F L K) (m : Small V F) (s : Simple V T.l F)
    (A : Annuli n K) :
    ∃ (P : ListData S n K) (f : Z → Edge S), P.A = A ∧ Model T V F P f := by
  obtain ⟨f,l,a⟩ := tags q m
  have lab (e : Z) : ((f e).1.1,(f e).2.1) = T.l e := Prod.ext (l _ false) (l _ true)
  have inj : Set.InjOn f (F : Set Z) := by
    intro x h y k g
    apply s false _ h _ k
    · exact (a _ _ h _ k).mp (congrArg Prod.fst g)
    rw [← lab,← lab y,g]
  obtain ⟨e,_⟩ := m.used
  letI : Nonempty Z := ⟨e⟩
  let b := Function.invFunOn f (F : Set Z)
  have inv (e) (h : e ∈ F) : b (f e) = e := inj.leftInvOn_invFunOn h
  exact ⟨⟨A,T.C ∘ b,fun w i => T.X i (b w)⟩,f,rfl,l,a,
    fun _ h => congrArg T.C (inv _ h),fun _ h i => congrArg (T.X i) (inv _ h)⟩

end
end Voronoi.ListCopies
