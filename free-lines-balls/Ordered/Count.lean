import Ordered.Crossings
import Ordered.Transversal
import FreeLines.Count

/-!
# Counting the ordered construction

Choose one axial pair, two distinct off-axis labels in increasing order,
and two independent signs. The resulting lines are all different, and
the count persists on an open set with a common strict transversal.
-/

open Filter Function
open scoped Topology
noncomputable section
namespace FreeLines.Ordered

abbrev Pair (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}
abbrev Data (b m : ℕ) := Fin b × Pair m × Bool × Bool

variable {b m n : ℕ} {D L s : ℝ} {P : Labels b m → Space}

private def orient (m : ℕ) : (Pair m × Bool) ≃ ↥(Finset.univ : Finset (Fin m)).offDiag where
  toFun w := if w.2 then
    ⟨w.1.1, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,w.1.2.ne⟩⟩
    else ⟨w.1.1.swap, Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _,Finset.mem_univ _,w.1.2.ne'⟩⟩
  invFun u := if h : u.1.1 < u.1.2 then (⟨u.1,h⟩,true)
    else (⟨u.1.swap,lt_of_le_of_ne (le_of_not_gt h) (Finset.mem_offDiag.mp u.2).2.2.symm⟩,false)
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,lt⟩,e⟩
    change i < j at lt
    cases e <;> simp [lt,lt.not_gt]
  right_inv := by
    rintro ⟨⟨i,j⟩,ne⟩
    by_cases h : i < j <;> simp [h]

theorem card_pair (m : ℕ) : Fintype.card (Pair m) * 2 = m*(m-1) := by
  have h := Fintype.card_congr (orient m)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin] at h
  rw [h, Nat.mul_sub, mul_one]

theorem card_data (b m : ℕ) : Fintype.card (Data b m) = 2*b*m*(m-1) := by
  simp only [Data, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ = 2*b*(Fintype.card (Pair m)*2) := by ring
    _ = _ := by rw [card_pair]; ring

def realizes (s : ℝ) (P : Labels b m → Space) (w : Data b m) (l : Chart) :=
  let i := w.2.1.1.1
  let j := w.2.1.1.2
  Certificate (support w.1 i j) P l ∧
  sector (grid 4 i) (grid 4 j) (angle m s) (rate j s) w.2.2.1 w.2.2.2 l

theorem unique {u v : Data b m} {l : Chart} (hu : realizes s P u l) (hv : realizes s P v l) :
    u = v := by
  rcases u with ⟨k,⟨⟨i,j⟩,lt⟩,e,f⟩
  rcases v with ⟨k',⟨⟨i',j'⟩,lt'⟩,e',f'⟩
  change i < j at lt
  change i' < j' at lt'
  have eq (m : Labels b m) : m ∈ labels (support k i j) ↔ m ∈ labels (support k' i' j') :=
    (hu.1.mem_iff m).trans (hv.1.mem_iff m).symm
  have hi : i = i' ∨ i = j' := by simpa [labels,support] using eq (.inr i)
  have hj : j = i' ∨ j = j' := by simpa [labels,support] using eq (.inr j)
  have em : i = i' := by omega
  have en : j = j' := by omega
  have g : k.castSucc = k'.castSucc ∨ k.castSucc = k'.succ := by
    simpa [labels,support] using eq (.inl k.castSucc)
  have h : k'.castSucc = k.castSucc ∨ k'.castSucc = k.succ := by
    simpa [labels,support] using (eq (.inl k'.castSucc)).symm
  have hk : k = k' := by
    apply Fin.ext
    rcases g with t|t
    · exact congrArg (fun m : Fin (b+1) => m.val) t
    rcases h with d|d
    · exact congrArg (fun m : Fin (b+1) => m.val) d.symm
    have d₁ : k.val = k'.val+1 := congrArg Fin.val t
    have d₂ : k'.val = k.val+1 := congrArg Fin.val d
    omega
  subst i' j' k'
  have ee : e = e' ∧ f = f' := branch.unique hu.2 hv.2
  rw [ee.1, ee.2]

theorem counted (h : Separated D P) (all : ∀ w : Data b m, ∃ l, realizes s P w l) :
    Many D (2*b*m*(m-1)) P := by
  choose l hl using all
  have inj : Injective (fun w => graph (l w)) := by
    intro u v e
    have eq := graph_injective e
    exact unique (hl u) (eq.symm ▸ hl v)
  let g : Data b m ↪ Line := ⟨_, inj⟩
  refine ⟨h, Finset.univ.map g, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ,card_data]
  · intro l hl'
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hl'
    exact (hl w).1.vertex (nodup _ w.2.1.2)

/-- The formula at all sufficiently small scales. -/
theorem valid (hL : 0 < L) (hD : D < L) (b m : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ P in 𝓝 (centers b m L s),
      Many D (2*b*m*(m-1)) P ∧ Pierced P := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Data b m,
      ∃ l, realizes s (centers b m L s) w l := by
    apply eventually_all.mpr
    rintro ⟨k,⟨⟨i,j⟩,lt⟩,e,f⟩
    exact one_branch hL k (show i < j from lt) e f
  filter_upwards [separated hL hD b m, pierced hL b m, all] with s hsep hp hs
  have ne : ∀ᶠ P in 𝓝 (centers b m L s), ∀ w : Data b m, ∃ l, realizes s P w l := by
    apply eventually_all.mpr
    intro w
    obtain ⟨l,hc,hb⟩ := hs w
    exact hc.nearby (sector.nearby hb)
  filter_upwards [hsep.nearby, hp.nearby, ne] with Q hq hT ha
  exact ⟨counted hq ha,hT⟩

theorem open_set (D : ℝ) (b m : ℕ) (h : b+1+m = n) :
    ∃ U : Set (Fin n → Space), IsOpen U ∧ U.Nonempty ∧ ∀ P ∈ U,
      Many D (2*b*m*(m-1)) P ∧ Pierced P := by
  let L := max D 2 + 1
  have hL : 0 < L := by unfold L; linarith [le_max_right D 2]
  have hD : D < L := lt_of_le_of_lt (le_max_left D 2) (lt_add_one _)
  obtain ⟨s,hs⟩ := (valid hL hD b m).exists
  have hc : Fintype.card (Labels b m) = Fintype.card (Fin n) := by simp [Labels,h]
  let e := Fintype.equivOfCardEq hc
  let Q := centers b m L s ∘ e.symm
  have t : Tendsto (fun P : Fin n → Space => P ∘ e) (𝓝 Q) (𝓝 (centers b m L s)) := by
    have eq : Q ∘ e = centers b m L s := by ext i; simp [Q]
    have cts : Continuous (fun P : Fin n → Space => P ∘ e) := by
      apply continuous_pi
      intro i
      exact continuous_apply _
    exact eq ▸ (cts.continuousAt (x := Q))
  have ne : ∀ᶠ P in 𝓝 Q, Many D (2*b*m*(m-1)) P ∧ Pierced P := by
    filter_upwards [t.eventually hs] with P hp
    have he : (P ∘ e) ∘ e.symm = P := by ext i; simp
    rw [← he]
    obtain ⟨many,l,hl,hT⟩ := hp
    exact ⟨many.relabel e,l,hl,fun i => hT (e.symm i)⟩
  obtain ⟨U,hu,ho,hq⟩ := eventually_nhds_iff.mp ne
  exact ⟨U,ho,⟨_,hq⟩,hu⟩

end FreeLines.Ordered
