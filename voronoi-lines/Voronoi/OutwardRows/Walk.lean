import Voronoi.OutwardRows.Rays

/-!
# Transfer along a short walk
-/

namespace Voronoi.OutwardRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OpposedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

def Step (T : Table S Z n) (f : Frame R3) (i j : Fin n) (x y : Z) :=
  ∀ a, From f (S.X (T.X i x)) (contact T i x a) (S.X (T.X j y))
    (contact T j y false) (contact T j y true)

def Local (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (f : Frame R3) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → Step T f i j e z

theorem Local.walk (p : Local T V E f) (w : Walk V E x k y)
    (gap : i.val+k < j.val) : Step T f i j x y := by
  induction w generalizing j with
  | start m =>
    exact p false _ m _ m rfl _ _ (show i < j from gap)
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val+k < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    have h := p a _ t.last _ m same _ _ high
    exact fun o => (ih low o).trans (h false) (h true)

def Ordered (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (f : Frame R3) :=
  ∀ ⦃x y⦄, Walk V E x 4 y → ∀ ⦃i j⦄, i < j → Step T f i j x y

theorem Ordered.sub (p : Ordered T V E f) (s : F ⊆ E) : Ordered T V F f :=
  fun _ _ c => p (c.sub s)

theorem Local.pick (p : Local T V E f) (many : StationWalks.span b 4 ≤ n) :
    ∃ t : Fin b ↪o Fin n, Ordered (T.pick t) V E f := by
  obtain ⟨t,_,g⟩ := StationWalks.sample many
  refine ⟨t,fun _ _ h i j lt => p.walk (i:=t i) (j:=t j) h ?_⟩
  have v := g lt
  omega

end
end Voronoi.OutwardRows
