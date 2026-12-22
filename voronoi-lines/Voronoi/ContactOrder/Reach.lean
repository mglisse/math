import Voronoi.ContactOrder.Ratio

/-!
# Reducing a graph of arbitrary chord lengths to two tests
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

/-- A longer continuation at the specified endpoint in the original group. -/
def grows (P : ListData S b K) (H : Finset (Edge S)) (M : ℝ) (a : Bool) (e : Edge S) :=
  ∃ w ∈ H, side a e = side a w ∧ M*P.D e ≤ P.D w

def one_large (P : ListData S b K) (H : Finset (Edge S)) (M : ℝ) :=
  ∀ e ∈ H, grows P H M false e → grows P H M true e → False

def few (P : ListData S b K) (H : Finset (Edge S)) (M θ : ℝ) :=
  ∀ a : Bool, ∀ U ⊆ H, (∀ e ∈ U, ∀ w ∈ U, side a e = side a w) →
    (∀ e ∈ U, ∀ w ∈ U, P.D e ≤ (1+θ)*P.D w) →
    (∀ e ∈ U, grows P H M (!a) e) → (U.image fun z => site z (!a)).card ≤ 2

variable {M θ : ℝ}

theorem limited (p : ¬grows P H M a e) (h : w ∈ H) (s : side a e = side a w) :
    P.D w ≤ M*P.D e := (lt_of_not_ge fun d => p ⟨w,h,s,d⟩).le

theorem few_copies (u : P.Valid H L) (s : F ⊆ H)
    (star : ∀ e ∈ F, ∀ w ∈ F, side a e = side a w)
    (size : (F.image fun e => site e (!a)).card ≤ 2) : F.card ≤ 2*L := by
  let B := F.image fun e => site e (!a)
  have f (i) (m : i ∈ B) : (F.filter fun e => site e (!a) = i).card ≤ L := by
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    refine le_trans (card_le_card ?_) (u.copies a (side a e) (labels e))
    intro w z
    obtain ⟨l,r⟩ := mem_filter.mp z
    have d := star _ l _ h
    simp only [mem_filter]
    refine ⟨s l,d,?_⟩
    cases a
    · exact Prod.ext (show w.1.1 = e.1.1 from congrArg Prod.fst d) r
    · exact Prod.ext r (show w.2.1 = e.2.1 from congrArg Prod.fst d)
  have t := sum_fiberwise_of_maps_to (s:=F) (t:=B) (g:=fun e => site e (!a))
    (fun e h => mem_image_of_mem _ h) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at t
  exact t.symm.le.trans ((sum_le_card_nsmul _ _ _ f).trans (Nat.mul_le_mul_right _ size))

theorem close_ratio {x y z : ℝ} (p : 0 < M) (r : 0 < θ) (q : 0 < z)
    (t : z ≤ M*y) (s : ‖x/z-y/z‖ < θ/M) : x ≤ (1+θ)*y := by
  rw [Real.norm_eq_abs,← sub_div] at s
  have v := (div_lt_div_iff₀ q p).mp (abs_lt.mp s).2
  apply le_of_mul_le_mul_right _ p
  linarith only [v,mul_le_mul_of_nonneg_left t r.le]

theorem few.count (p : few P H M θ) (u : P.Valid H L)
    (big : 0 < M) (small : 0 < θ) {c : ℝ → Fin n}
    (code : ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → c x = c y → ‖x-y‖ < θ/M)
    (s : F ⊆ H) (own : ∀ e ∈ F, ¬ grows P H M a e)
    (other : ∀ e ∈ F, grows P H M (!a) e) :
    Cheap F (n*(2*L)) := by
  apply one_end a
  intro t
  let B := F.filter fun e => side a e = t
  have sub : B ⊆ F := filter_subset _ _
  have star (e) (h : e ∈ B) (w) (m : w ∈ B) : side a e = side a w :=
    (mem_filter.mp h).2.trans (mem_filter.mp m).2.symm
  have cmp (e) (h : e ∈ B) (w) (m : w ∈ B) : P.D w ≤ M*P.D e :=
    limited (own _ (sub h)) (s (sub m)) (star e h w m)
  suffices p : B.card ≤ n*(2*L) by
    convert p using 1; congr 1; ext z; simp [B]
  rcases B.eq_empty_or_nonempty with z|⟨e,h⟩
  · rw [z,card_empty]; exact Nat.zero_le _
  let f (z) := c (P.D z/P.D e)
  have norm (z) (l : z ∈ B) : ‖P.D z/P.D e‖ ≤ M := by
    have a := u.positive (s (sub l))
    have b := u.positive (s (sub h))
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ b]
    exact cmp _ h _ l
  have m (i : Fin n) : (B.filter fun z => f z = i).card ≤ 2*L := by
    let V := B.filter fun z => f z = i
    have b : V ⊆ B := filter_subset _ _
    have d := b.trans (sub.trans s)
    have g (x) (l : x ∈ V) (y) (r : y ∈ V) := star _ (b l) _ (b r)
    refine few_copies u d g (p a V d g ?_ (fun _ k => other _ (sub (b k))))
    intro x l y r
    exact close_ratio big small (u.positive (s (sub h))) (cmp _ (b r) _ h)
      (code _ _ (norm _ (b l)) (norm _ (b r))
        ((mem_filter.mp l).2.trans (mem_filter.mp r).2.symm))
  have g := sum_fiberwise B f (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at g
  rw [← g]
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ _ (2*L) (fun i _ => m i)

end
end Voronoi.ContactOrder
