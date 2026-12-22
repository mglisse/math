import Voronoi.ContactOrder.Tweak

/-!
# Selecting strict pair wins on one transverse slice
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

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open Local
open Exposure Filter
open scoped Topology
variable {Z : Layout S} {safe : Safety S}

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem in_chart (w : Tweak Z P f g η ρ) (r : Retag F f o G) (i : G.edge)
    (p : Link P H f (r.src i)) (j) {s : Scale R3} (n : s.N = g.N) (d : s.D = P.D f) :
    Along (s.chart (P.Y f)) g.T (s.chart (Exposure.point Z G (P.next (r.src i) j) i))
      (‖P.V (r.src i) j c‖/s.D) (4000*η) := by
  obtain ⟨x,y⟩ := u.adjust w r i p j
  refine NearFoot.scale_along n ?_ ?_
  · unfold Local.Along
    rw [← map_sub]; linarith only [x]
  rw [← map_sub,d]; linarith only [y]

theorem selected_window (k) {s : Scale R3} (n : s.N = g.N) (d : s.D = P.D f)
    (l : Slice g (s.chart (P.Y f)) (P.A.lo k/s.D) 1 (s.chart X)) :
    Window g.N (P.Y f) (P.D f) (1/100000) X := by
  have b := P.A.lo_pos k
  have p := u.positive u.root
  have t := (P.A.valid k).trans (u.long _ u.root k)
  obtain ⟨x,y⟩ := NearFoot.horizontal_slice n l g.NT
  constructor
  · have v := norm_le_norm_sub_add (Height.h g.N X-Height.h g.N (P.Y f))
      (P.A.lo k • g.T)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos b,g.normT,mul_one] at v
    unfold Local.Along at x
    rw [map_sub]
    linarith only [x,t,v,p,mul_le_mul_of_nonneg_right u.tiny p.le]
  rw [map_sub]
  apply y.trans
  rw [d,one_mul,div_le_iff₀ p]
  linarith only [t,p,mul_le_mul_of_nonneg_right u.tiny p.le]

theorem choose_slice (r : Retag F f o G) (l : ∀ e ∈ F, Link P H f e)
    (cuts : AnnularCuts R3 0 n) (many : n+1+loss d₀ (Exposure.cap 0) ≤ b) (wide : 8 ≤ K)
    (w : Tweak Z P f g η ρ) (v : Good Z safe) :
    ∃ Q : G.edge → R3, (∀ i, Mixed.Win (v.move G).A (v.move G).B (G.l i) (G.m i) (Q i)) ∧
      (∀ i, Window g.N (P.Y f) (P.D f) (1/100000) (Q i)) ∧
      ∀ i j, Height.h g.N (Q j-Q i) = (inner ℝ (Q j) g.e-inner ℝ (Q i) g.e) • g.e := by
  let s : Scale R3 := ⟨g.N,g.normN,P.D f,u.positive u.root,(u.cap _ u.root).trans (by norm_num)⟩
  have d : s.D = P.D f := rfl
  have z : s.N = g.N := rfl
  obtain ⟨a,ok⟩ := u.pick_rows r l wide many
  obtain ⟨C,cuts',sel⟩ := cuts.sep (v.move G) s g (s.chart (P.Y f)) 1
  let V := C.image (fun v => v*s.D)
  have size : V.card + (∅ : Finset Unit).card < (univ.image a).card := by
    rw [card_empty,add_zero,card_image_of_injective _ a.injective,card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_image_le.trans cuts')
  obtain ⟨k,inside,free,_⟩ := select_run (P:=fun _ _ => True) (I:=P.A.interval) size
    (fun i _ j _ => (u.fits wide).candidates.disj i (mem_univ _) j (mem_univ _)) (by simp)
  have keep : Ready r P k := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp inside
    exact ok j
  have clear : ∀ t ∈ Set.Icc (P.A.lo k/2/s.D) (2*P.A.hi k/s.D), t ∉ C := by
    intro t ht mem
    exact free (t*s.D) ⟨(div_le_iff₀ s.pos).mp ht.1,(le_div_iff₀ s.pos).mp ht.2⟩
      (mem_image_of_mem _ mem)
  have pl := P.A.lo_pos k
  have central : P.A.lo k/s.D ∈ Set.Icc (P.A.lo k/2/s.D) (2*P.A.hi k/s.D) :=
    ⟨(div_le_div_iff_of_pos_right s.pos).mpr (by linarith only [pl]),
      (div_le_div_iff_of_pos_right s.pos).mpr (by linarith only [P.A.valid k,pl])⟩
  have all (i : G.edge) : ∃ X, Slice g (s.chart (P.Y f)) (P.A.lo k/s.D) 1 (s.chart X) ∧
      Both s (v.move G).A (v.move G).B (G.l i) (G.m i) (s.chart X) := by
    have a := l _ (r.mem i)
    have h := u.length _ a.mem k c
    obtain ⟨t,ht,sl⟩ := (u.in_chart w r i a k z d).slice (ξ:=1)
      (div_pos (pl.trans_le h.1) s.pos) (by linarith only [u.tiny]) (by linarith only [u.tiny])
    have ht' : t ∈ Set.Icc (P.A.lo k/2/s.D) (2*P.A.hi k/s.D) := by
      refine ⟨le_trans ?_ ht.1,ht.2.trans ?_⟩
      · rw [div_right_comm]
        gcongr; exact s.pos.le; exact h.1
      · rw [← mul_div_assoc]
        gcongr; exact s.pos.le; exact h.2
    obtain ⟨Y,y,v⟩ := sel _ _ clear i (mem_univ _) t ht'
      ⟨_,sl,v.both (G:=G) (e:=i) s (keep i)⟩ _ central
    exact ⟨s.physical Y,by rw [s.chart_physical]; exact y,by rw [s.chart_physical]; exact v⟩
  choose Q sl w using all
  exact ⟨Q,fun i => NearFoot.unchart (w i),fun i => u.selected_window k z d (sl i),
    fun i j => NearFoot.transverse_horizontal z (sl i) (sl j)⟩

end Scene

end
end Voronoi.ContactOrder
