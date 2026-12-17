import Proofs.Upper.PairReturn.Budget
import Proofs.Upper.VisitSlices.Range
import Proofs.Upper.RankEases.Basic

/-! Request the old exit on the two retained coordinates. Its norm
bounds the variation of the returned list. Protection supplies a floor
even when the entrance norm vanishes. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem select_pair {T : Finset (Fin d)}
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H)
    (hz : ∃ z ∈ silentSpace H A.waiting, Available T z)
    (ho : OfferedList G A a b q) (hy : MeetsRequest T K x y q)
    (ht : T.card = 2) (hb : mass T y ≤ L * mass T x) :
    Service G A T x a b M h (pairCost d K L) q := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hk)
  have ha := mass_nonneg (T := T) (x := x) (fun _ hi => hy.paid.start hi)
  have hf : Ledger.Floor T x q (mass T x / K) := by
    intro u hu
    exact (div_le_iff₀' hk').mpr (hy.protect _ hu)
  have hm : travel T q ≤ ((K*L*K : ℕ) : ℝ)*(mass T x / K) := by
    apply hy.cost.trans
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hk'.ne',mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hk'.le
  have hne := Finset.card_pos.mp (show 0 < T.card by omega)
  have hs := pair_service (h := h) hl hv ho hy.paid (silent_offers hg ho) hz hne
    ht.le (div_nonneg ha hk'.le) hf hm
  rw [ht] at hs
  exact hs

theorem pair_pick
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : C.Valid G A) (ha : PoolAt G A C)
    (hi : C.first ≤ i) (hij : i ≤ j) (hj : j ≤ C.last)
    (ho : OfferedList G A i j p) (hp : Ledger.Paid D x p)
    (hR : R ⊆ D) (hf : FreeOrder (D \ R) x p)
    (hn : ∀ l ∈ D, 0 ≤ c l)
    (he : PairStep (silentSpace H A.waiting) D C.letter L R x p c) :
    ∃ w, AtPeaks G A M h i j w ∧ w.length ≤ pairCost d K L ∧
      Budget C.letter p (w.map Site.move) ∧ Ledger.Paid D x (w.map Site.move) ∧
      ∀ l ∈ D, (p.sum-(w.map Site.move).sum) l ≤ c l := by
  obtain ⟨z,hz,hD⟩ := hz
  have hZ : Available R z := ⟨hD.1,fun _ hl => hD.2 _ (hR hl)⟩
  rcases he with he|⟨T,hT,ht,hx,hs,hm,hb⟩
  · obtain ⟨w,hw,hw',he',hp'⟩ := ((line_service (h := h) hl hv ho (hp.sub hR)
      (silent_offers hg ho) he ⟨z,hz,hZ⟩).restore hf)
    refine ⟨w,hw,hw'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
      exact_budget _ he',hp',?_⟩
    rw [he'.1,sub_self]
    exact hn
  have hT' := hT.trans hR
  let E : Visit d P := ⟨i,j,C.letter,p⟩
  have he : E.Valid G A := (ha.crop hc hi hij hj ho).1
  obtain ⟨q,hq,hu,hx'⟩ := hr _ hT' ht E he x (x+p.sum) (hp.sub hT')
    (fun _ h => hp.finish (hT' h)) (fun _ _ => le_rfl)
  change Budget C.letter p q at hu
  have ht' : Available T z := ⟨hZ.1,fun _ h => hZ.2 _ (hT h)⟩
  have hp' : Service G A R x i j M h (pairCost d K L) q := by
    have h₀ := select_pair (h := h) hk hl hv hg ⟨z,hz,ht'⟩ hq hx' ht hm
    rcases hx with rfl | hx
    · exact h₀
    exact service_transfer hg hx hs h₀
  obtain ⟨w,hw,hw',he',hp''⟩ := hp'
  have hg' := select_budget hu he'
  refine ⟨w,hw,hw',hg',paid_except hf hg' hp'',?_⟩
  rw [he'.1]
  have hs' : q.sum-p.sum ∈ silentSpace H A.waiting :=
    Submodule.sub_mem _ (RankEases.sum_mem (silent_offers hg hq))
      (RankEases.sum_mem (silent_offers hg ho))
  have hsign : ∀ l ∈ R, (p.sum-q.sum) l ≤ 0 := by
    have hh := hs _ hs' (by
      intro l h
      have h' := hx'.exit l h
      simp only [Pi.add_apply,Pi.sub_apply] at h' ⊢
      linarith only [h'])
    intro l h
    exact sub_nonpos.mpr (sub_nonneg.mp (hh l h))
  intro l h
  by_cases h' : l ∈ R
  · exact (hsign _ h').trans (hn l h)
  exact hb _ hu.1 ⟨q,hu.2⟩ hsign l (Finset.mem_sdiff.mpr ⟨h,h'⟩)

end VASS.Ordinary.Raw.Terminal.Redemption
