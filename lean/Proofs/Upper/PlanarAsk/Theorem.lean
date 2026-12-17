import Statements.PlanarAsk
import Proofs.Upper.PaidAlphabet.Theorem
import Proofs.Upper.PlanarTests.Extremes
import Proofs.Upper.PlanarTests.Transfer
import Proofs.Upper.RangeService.Pair

/-! On a planar projection one pair of extreme coordinates works on
the whole word. After one test is omitted on each small piece, line
selection costs no further height tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain Redemption

variable {d P a b h M : ℕ} {G : List (Arc d)} {C : Chunk d} {H : Space d}
    {T : Finset (Fin d)} {x : Stock d} {cs : List (Visit d P)}

theorem line_cover (hl : G.length ≤ M) (hv : BoundUpdates G M) (hg : cycleSpace G ≤ H)
    (hr : rankOn (silentSpace H C.waiting) T ≤ 1)
    (ha : ∃ z ∈ silentSpace H C.waiting, Available T z)
    (hm : 4*d+2 ≤ M) (hcs : Visits G C a b cs) (hp : Ledger.Paid T x (moves cs)) :
    Alphabet.Cover G C T x a b M h cs := by
  by_cases hn : cs = []
  · subst cs
    cases hcs
    exact Alphabet.Cover.nil (fun _ hi => hp.start hi)
  have hab := hcs.nonnil hn
  have ho := hcs.source hab
  obtain ⟨t,ht,ht',he⟩ := line_service (h:=h) hl hv ho hp (silent_offers hg ho) hr ha
  intro i j hi hj _
  exact ⟨t,ht.sub hi (by omega),
    ht'.trans (hm.trans (Nat.le_mul_of_pos_left M (List.length_pos_of_ne_nil hn))),he⟩

theorem planar_ask : PlanarAsk := by
  obtain ⟨c,hc⟩ := Alphabet.paid_alphabet
  refine ⟨c,?_⟩
  intro d P n K G C H S μ R p q hg hr ha hk hK test hR hl hv hb k a b x bs hbs hn hx hp
  obtain ⟨T,hT,h₂,hn',hs⟩ := planar_tests _ _ hr ha
  have h₁ : ∃ z ∈ silentSpace H C.waiting, Available T z := by
    obtain ⟨z,hz,hz'⟩ := ha
    exact ⟨z,hz,hz'.1,fun _ hi => hz'.2 _ (hT hi)⟩
  have ht : Ledger.Paid T x (moves bs) := fun u hu i hi => hp u hu i (hT hi)
  have h : Alphabet.Ask G C T x a b bs μ R p q k := by
    by_cases hne : S.Nonempty
    · let I : Alphabet.Entrances G C P := ⟨fun _ => True,fun _ _ _ _ => trivial⟩
      let B := pieces d n K (ratio c d P n K)
      have he : Alphabet.OnEasy G C P T I B n μ R p q 0 := by
        intro i j y ds hv' _ _ hp' hs' l u z _ _ hw
        refine ⟨l,u,⟨le_rfl,le_rfl,by simpa using hw⟩,?_⟩
        exact easy_pair (hl _) (hv _) hg h₁ h₂ (hb _) hv' hp' hs'
      have h₀ := hc G C T I K n 0 μ R p q hk (hn' hne) (hK T hT) test hR he
        Finset.univ a b x bs hbs hn trivial ht (fun _ _ => Finset.mem_univ _)
      rwa [Finset.card_univ] at h₀
    intro i j z _ _ hw
    refine ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
      (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,?_⟩
    have ht' : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hne ⟨i,hT hi⟩
    have h' : rankOn (silentSpace H C.waiting) T ≤ 1 :=
      (full_on_support (projected_support _ T)).1.trans (by simp [ht'])
    exact line_cover (hl _) (hv _) hg h' h₁
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hb _)) hbs ht
  intro i j z hi hj hz
  obtain ⟨u,v,h₀,h₁⟩ := h i j z hi hj hz
  exact ⟨u,v,h₀,fun _ _ hu hv hij => service_transfer hg hx hs (h₁ _ _ hu hv hij)⟩

end VASS.Ordinary.Raw.Terminal.Outer
