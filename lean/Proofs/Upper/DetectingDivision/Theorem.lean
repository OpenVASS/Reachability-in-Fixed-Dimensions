import Proofs.Upper.DetectingDivision.Scale

/-! Choose the gap bands before dividing any visits. Their
ratios affect the size of the floor calls, while the test
count uses only the finite alphabets. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}

theorem detecting_division : DetectingDivision := by
  intro s
  obtain ⟨g,hfl⟩ := detecting_floor s
  refine ⟨g,?_⟩
  intro e w u
  obtain ⟨g',hmark⟩ := detecting_groups
  obtain ⟨l,hl,hphys⟩ := uniform_physical uniform_prices
  obtain ⟨t,hbands⟩ := gap_bands
  obtain ⟨z,hz⟩ := band_cost l g' t w
  obtain ⟨v,_,htest⟩ := Reservation.test_size e
  obtain ⟨f,hf⟩ := hfl e z u
  refine ⟨f+v+e,?_⟩
  intro r c hr ih hlong d P L k a b G A H T x cs α μ R sc V hs ht hT hd hP hk
    hmon hμ hrec hab hb hv hp hn hpaid ha hfloor htravel hR N
  rcases ha.eq_or_lt with he|ha
  · subst α
    rw [mul_zero] at htravel
    intro i j q hw
    have hw' : i + Scan.width d q ≤ j :=
      (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw
    have ho := hv.source (Nat.lt_succ_of_le hab)
    rw [Nat.add_sub_cancel] at ho
    refine ⟨i,j,⟨le_rfl,le_rfl,hw'⟩,?_⟩
    have hX : price e L ≤ μ (R i) :=
      (price.mono (by omega) (Nat.le_add_right ..)).trans (hμ _)
    have hn : 1 ≤ N*(supportSize d (L+1)+2) := Nat.mul_pos (round_pos ..) (Nat.succ_pos _)
    exact (at_zero hr ih sc (by omega) hb ho hpaid htravel hX).relax le_rfl
      (Nat.le_mul_of_pos_left _ hn) le_rfl le_rfl
  obtain ⟨β,hβ,hf₀,hu,htr⟩ := normalize hfloor ha htravel (price 0 L)
  let p : RR.Input := ⟨d,P,L,1,T.card,sc.dim,hP,Nat.succ_pos _,
    by simpa using Finset.card_le_univ T⟩
  let C := RR.cost l g' p
  let U := (RR.ratio 0 w L:ℝ)*β
  let W := RR.bands l g' t 0 w p
  have h₁ : 1 ≤ price l L := (hl.trans (Nat.le_add_left ..)).trans (selectionCost.ge ..)
  have hC : 1 ≤ C := by
    unfold C RR.cost
    exact (h₁.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))).trans (elementary_ge ..)
  have hU : 0 < U := by unfold U RR.ratio; positivity
  obtain ⟨B,hB⟩ := hbands d C (RR.ratio 0 w L) U β hC hU le_rfl
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,rank_empty] at hT
    omega
  have hdata : Data G A H T B U β P (L+1) W g' :=
    ⟨sc.space,hne,price l L,h₁,fun S => hphys G A S P L sc.dim hP sc.length sc.updates,hB⟩
  have htest' := htest d L P sc.dim hP
  have hcost (i) : price v (L+i) ≤ μ i :=
    (price.mono (by omega) le_rfl).trans (hμ _)
  have hcost' (i) : price f (L+i) ≤ μ i :=
    (price.mono (by omega) le_rfl).trans (hμ _)
  have hrules : Rules G A H T B U β P (L+1) W g' L c r e k μ := by
    refine ⟨hdata,hmark,sc,hs,ht,hd,hr,ih,hmon,fun i => (htest'.positive i).trans (hcost _),
      fun i => (htest'.cap i).trans (hcost _),fun i => (htest'.failed i).trans (hcost _),?_,hrec⟩
    intro a' b' y ds R' ha' hds hpo hlen he hfl' hx ht' hR' i j q ho
    have hb' : U ≤ (price z L:ℝ)*(B.high (d+1)/4) := valid_cost hB (hz p)
    obtain ⟨i',j',hw,hplan⟩ := hf r c hr ih hlong G A H T y ds _ R' sc hs ht hT hd hP ha'
      hds hpo hlen he (div_pos (hB.positive _) (by norm_num)) hfl'
      (hx.trans hb') (ht'.trans hb') hR' i j q
      ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right hk q)) _).trans ho)
    refine ⟨i',j',hw,?_⟩
    rw [one_mul]
    exact hplan.relax le_rfl (hcost' _) (hcost' _) le_rfl
  have hval : U = ((price 0 L:ℝ)+2)*((price w L:ℝ)+1)*β := by
    simp [U,RR.ratio]
  obtain ⟨ys,hys,heq⟩ := divide hB sc.run hv hp hn hpaid hf₀
    (by rw [hval]; exact hu) (by rw [hval]; exact htr)
  intro i j q ho
  obtain ⟨i',j',hw,hplan⟩ :=
    detecting_schedule G A H T B U β μ R x ys hrules hab hys hR i j q ho
  exact ⟨i',j',hw,transfer hplan heq⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
