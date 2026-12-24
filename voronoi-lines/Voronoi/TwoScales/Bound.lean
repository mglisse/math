import Voronoi.TwoScales.Place

/-!
# A counting theorem for marks measured at two spatial scales
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

structure Model (S : Sample R3 χ) (P : Angles χ) (a t : Finset S.label → ℝ)
    (c B η C K : ℝ) (F : S.label → S.label → Prop) : Prop where
  setup : ShortPairs.Setup S a t K
  limits : Chords.Limits c (P.atQ 0).δ B S
  placed : Placed S C F
  wide : ∀ ⦃i x y⦄, S.Hit i x y → F x y → Wide S a K i x y
  long : ∀ ⦃i x y⦄, S.Hit i x y → ¬ F x y → Long S c B η i x y

def Encoded (S : Sample R3 χ) (J : ℝ) :=
  ∃ (β : Type) (_ : Fintype β) (_ : LinearOrder β) (π₀ : β → S.label)
      (name : S.label → S.label → β) (marks : Finset S.label → Finset β),
    Names S.M π₀ name marks ∧ (∀ x y, π₀ (name x y) = x) ∧
    Locked S name J (Chords.slope S) ∧ Locked S name J (Chords.volume S)

def Built (P : Angles χ) (c B η C K : ℝ) (S : Sample R3 χ) :=
  ∃ a t F, Model S P a t c B η C K F

theorem encoded (V : Motion χ) (d : Chords.Parameters P c B A J r) (pc : 1 ≤ C)
    (pe : 0 < η) (le : η ≤ c^2/10000) :
    Guard.Bound (χ:=χ) (fun S => Built P c B η C K S ∧ Encoded S J) := by
  let R := max 1 (max r (max (1000000000*K) (20200/η)))
  have pr : 1 ≤ R := le_max_left _ _
  have rr : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have ss : max (1000000000*K) (20200/η) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have step : 20100 < η*R := by
    rw [mul_comm]
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200)
      ((div_le_iff₀ pe).mp ((le_max_right _ _).trans ss))
  let m := 4+d.size V
  obtain ⟨n₀,pack⟩ := Spatial.packing (R3 × ℝ) (64*ratio C R+2)
  obtain ⟨k₀,tree⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨v,p,t⟩ := radius_count
  have s := small_price V m (d.slow_cost V)
  refine ⟨_,Branches.toll_small (turns V m n₀) (k₀*2) s ((Repetition.Small.const 113).mul p),?_⟩
  rintro S ⟨⟨a,t₀,F,z⟩,β,u,w,π₀,name,marks,h,left,lock,vol⟩
  exact placed V pc pr pack tree z.placed (t S) h
    (short_test z.setup ((le_max_left _ _).trans ss) z.wide (Nat.le_add_right _ _))
    (long_test V d z.limits rr pe le step left lock vol z.long (Nat.le_add_left _ _))

/-- The extra colors used to encode slope and volume are fixed before
placing the marks on the tree. -/
theorem count (V : Motion χ) (d : Chords.Parameters P c B A J r) (pc : 1 ≤ C)
    (pe : 0 < η) (le : η ≤ c^2/10000) {Q : Sample R3 χ → Prop}
    (plan : ∀ S, Q S → ∀ U, ∀ h : U ⊆ S.M, Built P c B η C K (S.within U h)) :
    Guard.Bound (χ:=χ) Q := by
  obtain ⟨D,g⟩ := pow_unbounded_of_one_lt J (by norm_num : (1:ℝ) < 2)
  refine (encoded (K:=K) V d pc pe le).partition (((D+2)^2)^4) ?_
  intro S h
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨δ,c,m,a⟩ := marked g.le (Chords.slope S) (Chords.volume S)
  refine ⟨δ,c,m,?_⟩
  intro i l
  obtain ⟨p,v,w,read,u,k,b⟩ := encode (α:=S.label) (a i l)
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨plan S h _ sub,S.label ×ₗ S.label,inferInstance,inferInstance,p,v,w,u,k,?_,?_⟩
  · exact locked d.room.pk (Prod.fst ∘ read) fun _ m _ e _ y ne =>
      congrArg Prod.fst (b _ m _ e _ y ne)
  exact locked d.room.pk (Prod.snd ∘ read) fun _ m _ e _ y ne =>
    congrArg Prod.snd (b _ m _ e _ y ne)

end
end Voronoi.TwoScales
