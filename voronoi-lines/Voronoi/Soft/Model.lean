import Voronoi.Soft.Inner

/-!
# Counting paths with the two modified tests
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

open TwoScales

/-- The lower test can be replaced without changing the order in
which the top rows and the direction grid are selected. -/
def Bottom (S : Sample R3 χ) (F : S.label → S.label → Prop) (K : ℝ) :=
  ∀ {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
    {R : ℝ} {m n₀ : ℕ}, K ≤ R → 5 ≤ m → Test S π₀ name F (ShortPairs.length S) R m n₀

structure Model (S : Sample R3 χ) (P : Angles χ)
    (c B η C K : ℝ) (F : S.label → S.label → Prop) : Prop where
  limits : Chords.Limits c (P.atQ 0).δ B S
  placed : Placed S C F
  bottom : Bottom S F K
  long : ∀ ⦃i x y⦄, S.Hit i x y → ¬ F x y → Outer S c B η i x y

def Built (P : Angles χ) (c B η C K : ℝ) (S : Sample R3 χ) :=
  ∃ F, Model S P c B η C K F

theorem price_at {j₀ : ℕ} (V : Motion χ) (pv : ∀ b, Agreement.Bound j₀ (V.price b))
    (d : Chords.Parameters P c B A J r) (pz : Agreement.Bound j₀ P.labels) (m : ℕ) :
    Agreement.Bound j₀ (priceAt V m (price V (d.cost V))) := by
  have s : Agreement.Bound j₀ (price V (d.cost V)) :=
    (OneBand.density (pv _)).add ((d.cost_at V (pv _) pz).mul (.const _))
  have a : Agreement.Bound j₀ (TwoScales.cost V m (price V (d.cost V))) :=
    ((OneBand.density (pv _)).add s).mul (.const _)
  exact a.add a

theorem encoded {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (d : Chords.Parameters P c B A J r) (pc : 1 ≤ C)
    (pe : 0 < η) (le : η ≤ c^2/10000) :
    Guard.Bound (χ:=χ) (fun S => Built P c B η C K S ∧ Encoded S J) (Agreement.Bound j₀) := by
  let R := max 1 (max r (max K (20200/η)))
  have pr : 1 ≤ R := le_max_left _ _
  have rr : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have ss : max K (20200/η) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have step : 20100 < η*R := by
    rw [mul_comm]
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200)
      ((div_le_iff₀ pe).mp ((le_max_right _ _).trans ss))
  let m := 5+rows V (d.size V)
  obtain ⟨n₀,pack⟩ := Spatial.packing (R3 × ℝ) (64*ratio C R+2)
  obtain ⟨k₀,tree⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨v,p,t⟩ := radius_count_at j₀
  have s := price_at V pv d pz m
  refine ⟨_,Branches.toll_at (turns V m n₀) (k₀*2) s ((Agreement.Bound.const 113).mul p),?_⟩
  rintro S ⟨⟨F,z⟩,β,u,w,π₀,name,marks,h,left,lock,vol⟩
  exact TwoScales.placed V (g:=price V (d.cost V)) pc pr pack tree z.placed (t S) h
    (z.bottom ((le_max_left _ _).trans ss) (Nat.le_add_right _ _))
    (long_test V d z.limits rr pe le step left lock vol z.long pr (Nat.le_add_left _ _))

/-- The extra colors used to encode slope and volume are fixed before
placing the marks on the tree. -/
theorem model_count {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (d : Chords.Parameters P c B A J r) (pc : 1 ≤ C)
    (pe : 0 < η) (le : η ≤ c^2/10000) {Q : Sample R3 χ → Prop}
    (plan : ∀ S, Q S → ∀ U, ∀ h : U ⊆ S.M, Built P c B η C K (S.within U h)) :
    Guard.Bound (χ:=χ) Q (Agreement.Bound j₀) := by
  obtain ⟨D,g⟩ := pow_unbounded_of_one_lt J (by norm_num : (1:ℝ) < 2)
  refine (encoded (K:=K) V pv pz d pc pe le).partition (((D+2)^2)^4) ?_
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
end Voronoi.Soft
