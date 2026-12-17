import Proofs.Upper.PolarPayment.Rate
import Proofs.Upper.StockService.Targets

/-! The polar case implies payment on every word with bounded movement relative to its floor. The exponent of the scan is elementary in n. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

open Budget Bounds

theorem polar_floor (h : PolarPayment) : FloorPayment := by
  obtain ⟨z,c,l,u,v,w,hh⟩ := block_request
  intro b a
  obtain ⟨t,hat,hcost⟩ := section_rate a z c l u v w
  obtain ⟨f,g,hpol⟩ := h b a t
  obtain ⟨g',G',hread⟩ := reading_rate g
  let m := t+f+2
  refine ⟨m+1,G',?_⟩
  intro d r G H J C n L P s h₀ U K hd hp hd' hp' hl hg hs hJ hresp hr hU late
    M hk hk' hret test R p q hm hi hj E ν T a' b' x cs A hv hpool hn hx hpay ha hf ht
  have hr' : 2 ≤ r := by omega
  have hcard : T.card ≤ d := by simpa using Finset.card_le_univ T
  obtain ⟨he,hke,hE,hcount⟩ := hread d P n (T.card-1) hd hp (by omega)
  let e := elementary g' n+1
  let μ := fun j => selectionCost m r e (L+s+j)
  let D := sectionWidth d P L M K z c l
  let N := 2*(L+1)
  have hsum : D + plainCost u v d L M D + pieces d N K (ratio w d P N K)*(4*d+2)
      ≤ selectionCost t 3 1 L := hcost d P L K hd' hp' hk'
  have hD : 1 ≤ D := (show 0 < D from by
    unfold D sectionWidth faceSize floorFactor riseSize
    simp only
    positivity)
  have hnμ (j) : selectionCost t 3 1 L ≤ μ j :=
    selectionCost.mono (by unfold m; omega) hr (Nat.succ_pos _) (by omega)
  have hlμ (j) : L ≤ μ j := (show L ≤ L+s+j+m by omega).trans (selectionCost.ge ..)
  have hvμ : VisitTest G C P μ := relax_test test
    (fun _ _ h => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left h _))
    (fun _ => selectionCost.mono (by unfold m; omega) le_rfl (Nat.succ_pos _) le_rfl)
  have hdμ (j) : 2*μ j ≤ ν j :=
    (site_total hr' (Nat.succ_pos _) (show 2 ≤ L+s+j+m by unfold m; omega)).trans
      (selectionCost.mono le_rfl le_rfl hE le_rfl)
  have hsigns := late.available (D:=T) (Finset.Subset.refl _)
  have hdim : rankOn (silentSpace H C.waiting) T = 3 := by
    rw [rank_supported late.support,late.silent]
  apply Ask.raise _ hcount
  apply hh (L:=L) (K:=K) (M:=M) G C H T μ R p q x cs A ν hg hs hdim hsigns hk
    hret hvμ hm (fun j => hl.trans (hlμ j))
    (fun j z hz i => (late.letters.1 z hz i).trans (hp'.trans (hlμ j)))
    (fun j => le_trans ((Nat.le_add_left ..).trans hsum) (hnμ j))
    (fun j => le_trans ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hsum)) (hnμ j)) hdμ hke _ hv hpool hn hx hpay ha hf ht
  intro α hα j hj₁ hj₂
  have hsolve := hpol G H J C n L P s h₀ U K hd hp hd' hp' hl hg hs hJ hresp hr hU
    late hk hk' hret test D α R p j hD (by omega) hα hm hj₁ hi ((hm hj₂).trans hj)
  intro i k i' k' y us W ds es vs Ω γ τ S I fs m' t' g' all hβ hγ hy hpool' hpaid hra ht' hu
  have ask := hsolve i k i' k' y us W ds es vs Ω γ τ S I fs m' t' g'
    hβ hγ hy hpool' hpaid hra ht' hu
  exact (ask.raise he).widen (fun _ =>
    selectionCost.mono (by unfold m; omega) le_rfl he le_rfl)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
